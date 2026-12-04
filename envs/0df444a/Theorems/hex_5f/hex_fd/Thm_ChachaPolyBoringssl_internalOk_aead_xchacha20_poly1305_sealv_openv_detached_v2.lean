-- Prove2me | Theorems.hex_5f.hex_fd.Thm_ChachaPolyBoringssl_internalOk_aead_xchacha20_poly1305_sealv_openv_detached_v2
-- name    : ChachaPolyBoringssl.internalOk_aead_xchacha20_poly1305_sealv_openv_detached_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:26:19.396568+00:00
-- url     : https://prove2.me/theorems/5ffd4a56-bf9d-5e52-b3d3-a174bfd121de
-- title:
--   e_chacha20poly1305.cc, aead_xchacha20_poly1305_sealv and _openv_detached — XChaCha20-Poly1305 through the HChaCha20 subkey
-- statement:
--   Total correctness of the two XChaCha20-Poly1305 methods of `e_chacha20poly1305.cc` (symbols `xSealvSym`, `xOpenvSym`), not exported, under `internalOk` with `xSealvSpec` and `xOpenvSpec` and the library-state representation `repC` (bundle `ChachaPolyBoringssl_AeadSpecV2`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition with every byte it owns or reads below $2^{48}$, each returns with its postcondition, the stack pointer and callee-saved registers restored and the frame untouched, or, when the call fails (`sealErr .xchacha` names an error; for open, `xOpenvFails`: `openErr .xchacha` names one or the tag does not match) on a thread that has no error state yet, the process ends for lack of memory. Both take a context and are otherwise the ChaCha20-Poly1305 glue (`gSealvSpec`, `gOpenvSpec`) without the `tag_len` argument. Ghost: the 576 context bytes $c$, the key, the tag length $tl$, and the vector ghost (iovecs, AAD chunks, where the nonce and each chunk lie, nonce, tag bytes $t$, error state $q$: `none` while the thread has none, else `some` of its queue).
--
--   Common precondition: the 576 bytes $c$ at `ctx` (`x0`, owned or read-only) with `CtxOk env.pl .xchacha key tl c` (the `aead` pointer is XChaCha20-Poly1305's method table, `state[0..32)` the 32-byte key, the `tag_len` byte $tl$ with $1 \le tl \le 16$); the iovec array at `x1` holding `{out, in, len}` for each of the `x2` iovecs, each in place or in separate buffers; the AAD array, whose address and count are the two words on the stack at `sp`, holding `{in, len}` for each AAD chunk; `libState repC env q`. The nonce and each AAD chunk are owned or read-only on their own, or, for open, when there are one iovec and one AAD chunk (`VecG.InsideShape`), inside the iovec's output; for seal, when there are one AAD chunk and one or two iovecs (`VecG.SealInsideShape`), inside the regions `VecG.sealRegions` lists (the first iovec's output, extended over `out_tag` when there is one iovec and `out_tag` directly follows its output (the layout `EVP_AEAD_CTX_seal` passes)), and with two iovecs and one AAD chunk the second iovec's input may lie inside the first iovec's output (`in2Inside`, `VecG.iovecsPreAt`); read as on entry (`ReadInside`). All the owned and read-only regions are disjoint, except an iovec's input and output when in place. The input lengths and the AAD chunk lengths each add up to less than $2^{64}$ (`VecG.Sized`), which the public callers check first. In every case the context, both arrays, the stack words, and the AAD chunks and nonce lying on their own are handed back.
--
--   `aead_xchacha20_poly1305_sealv(ctx, iovecs, out_tag, out_tag_len, nonce, aadvecs)` (frame 5,440 bytes):
--   - **Before:** `x4` $= |t|$ owned bytes at `out_tag` (`x3`); 8 owned bytes at `out_tag_len` (`x5`); `x7` nonce bytes at `x6`.
--   - **After:** with $pt$ = `inputs` and $(ct, tag)$ = `xaeadEncrypt key nonce (aadOf as) pt` (AEAD_XChaCha20_Poly1305): `w0` $= 1$, $ct$ in the outputs cut like the inputs, the first $tl$ bytes of $tag$ followed by $t$ from byte $tl$ on at `out_tag`, $tl$ at `out_tag_len`, the error state still $q$.
--   - **Fails** (`sealErr .xchacha`, in this order): a nonce of other than 24 bytes: `CIPHER_R_UNSUPPORTED_NONCE_SIZE`; `out_tag` shorter than $tl$: `CIPHER_R_BUFFER_TOO_SMALL`; $|pt| \ge 2^{38} - 64$: `CIPHER_R_TOO_LARGE`. Then `w0` $= 0$, the outputs, `out_tag` and `out_tag_len` unchanged, the code $c$ pushed (`libPushed repC env q c`).
--
--   `aead_xchacha20_poly1305_openv_detached(ctx, iovecs, nonce, in_tag, aadvecs)` (frame 5,424 bytes):
--   - **Before:** `x4` nonce bytes at `x3`; `x6` $= |t|$ tag bytes $t$ at `x5` (owned or read-only).
--   - **After:** with $ct$ = `inputs`, the decryption `Kind.stream .xchacha key nonce ct` (`chacha20Encrypt` under the subkey `xSubkey key nonce` from block counter 1 with the nonce `xNonce nonce`) in the outputs cut like the inputs; `w0` $= 1$ with the error state still $q$ when the first $tl$ bytes of `Kind.tag .xchacha key nonce (aadOf as) ct` equal $t$.
--   - **Fails** (`openErr .xchacha`, in this order, before decrypting): a nonce of other than 24 bytes: `CIPHER_R_UNSUPPORTED_NONCE_SIZE`; $|t| \ne tl$: `CIPHER_R_BAD_DECRYPT`; $|ct| \ge 2^{38} - 64$: `CIPHER_R_TOO_LARGE`; then `w0` $= 0$, the outputs unchanged, the code $c$ pushed (`libPushed repC env q c`). After decrypting, a tag mismatch: `w0` $= 0$, `CIPHER_R_BAD_DECRYPT` pushed, the decryption left in the outputs.
--
--   The methods read only the key and the tag length from the context; the contract also requires its `aead` pointer to be XChaCha20-Poly1305's table, as every context initialised for this AEAD has it.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc (aead_xchacha20_poly1305_sealv, aead_xchacha20_poly1305_openv_detached)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.internalOk_aead_xchacha20_poly1305_sealv_openv_detached_v2 :
    internalOk xSealvSym (xSealvSpec (fr "aead_xchacha20_poly1305_sealv") repC) ∧
      internalOk xOpenvSym (xOpenvSpec (fr "aead_xchacha20_poly1305_openv_detached") repC) := by
  sorry
