-- Prove2me | Theorems.hex_a3.hex_c2.Thm_ChachaPolyBoringssl_internalOk_chacha20_poly1305_sealv
-- name    : ChachaPolyBoringssl.internalOk_chacha20_poly1305_sealv
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-04T01:56:44.44371+00:00
-- url     : https://prove2.me/theorems/a3c23128-4fba-5c03-a595-bb0f811eb07c
-- title:
--   e_chacha20poly1305.cc, chacha20_poly1305_sealv — RFC 8439 encryption and tag over iovecs, on both the assembly and the C path
-- statement:
--   Total correctness of the static C function `chacha20_poly1305_sealv(key, iovecs, out_tag, out_tag_len, nonce, aadvecs, tag_len)` of `e_chacha20poly1305.cc` (symbol `glueSealvSym`), not exported, under `internalOk` with `gSealvSpec`, the library-state representation `repC` and a stack frame of 5,264 bytes (bundle `ChachaPolyBoringssl_AeadSpec`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition with every byte it owns or reads below $2^{48}$, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched, or, when the call fails on a thread that has no error state yet, the process ends for lack of memory. Each `Span` is a pointer and a length: `key` in `x0`, `iovecs` in `x1`, `x2`, `out_tag` in `x3`, `x4`, `out_tag_len` in `x5`, `nonce` in `x6`, `x7`, and three words on the stack at `sp`: the AAD array's address, its count, and `tag_len`. Ghost: the key, the tag length $tl$, the iovecs, the AAD chunks, the nonce, the bytes $t$ at `out_tag`, the 8 bytes at `out_tag_len`, the error state $q$ (`ErrQ`: `none` while the thread has none, else `some` of its queue), which buffers are read-only, and where the nonce and each AAD chunk lie (`ArgAt`).
--   - **Before:** the 32-byte key at `key` (owned or read-only); the iovec array at `x1` (owned or read-only) holding `{out, in, len}` for each of the `x2` iovecs, each with `len` input bytes and `len` output bytes, in place or in separate buffers (the input owned or read-only); the AAD array (owned or read-only) holding `{in, len}` for each AAD chunk; `x4` $= |t|$ owned bytes at `out_tag`; 8 owned bytes at `out_tag_len`; `x7` nonce bytes at `x6`; each AAD chunk and the nonce owned or read-only on its own, or, when there is one AAD chunk and one or two iovecs (`VecG.SealInsideShape`), inside the regions `VecG.sealRegions` lists: with one iovec, its output or `out_tag`; with two, the first iovec's output (`inside`: the entry memory holds them there, `ReadInside`); $1 \le tl \le 16$; `libState repC env q` (the library state with error state $q$, the allocator's pool and `errno`). All the owned and read-only regions are disjoint, except an iovec's input and output when in place.
--   - **After:** with $pt$ = `inputs` (the iovecs' inputs concatenated), $ct$ = `chacha20Encrypt key 1 nonce pt` and $tag$ = `aeadTag key nonce (aadOf as) ct` (the AAD chunks concatenated): `w0` $= 1$, $ct$ in the outputs cut like the inputs (`cutLike`), the first $tl$ bytes of $tag$ followed by $t$ from byte $tl$ on at `out_tag`, $tl$ (8 bytes, little-endian) at `out_tag_len`, the error state still $q$. The nonce and the AAD are those on entry.
--   - **Fails** (`sealErrChacha`, in this order): `out_tag` shorter than $tl$: `CIPHER_R_BUFFER_TOO_SMALL`; a nonce of other than 12 bytes: `CIPHER_R_UNSUPPORTED_NONCE_SIZE`; $|pt| \ge 2^{38} - 64$: `CIPHER_R_TOO_LARGE`. Then `w0` $= 0$, the outputs, `out_tag` and `out_tag_len` unchanged, and that code $c$ pushed (`libPushed repC env q c`: for `some q`, `errPush q c`, the 15 most recent errors; for `none`, a new state holding $c$, or, only when the C library is not reliable, still `none`).
--   - In every case the key, both arrays, the stack words, and the AAD chunks and nonce lying on their own are handed back.
--
--   The contract does not depend on the path taken (the assembly kernel for at most two iovecs and one AAD chunk, `CRYPTO_chacha_20` with the C Poly1305 otherwise). The input lengths and the AAD chunk lengths each add up to less than $2^{64}$ (`VecG.Sized`), which the public callers check first. The C function checks neither $tl$ nor aliasing; the contract requires $1 \le tl \le 16$ and disjoint buffers as preconditions, except that, for one AAD chunk and one iovec (the shape `EVP_AEAD_CTX_seal` passes) or two (the shape `EVP_AEAD_CTX_seal_scatter` with an extra input passes), the nonce and the AAD may lie inside the regions `VecG.sealRegions` lists, and with two iovecs the second iovec's input may lie inside the first iovec's output (`in2Inside`, `VecG.iovecsPreAt`; it is then not handed back). A plaintext of exactly $2^{38} - 64$ bytes, RFC 8439's maximum, is refused.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc (chacha20_poly1305_sealv)

import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec

open ChachaPolyBoringssl

theorem ChachaPolyBoringssl.internalOk_chacha20_poly1305_sealv :
    internalOk glueSealvSym (gSealvSpec (fr "chacha20_poly1305_sealv") repC) := by
  sorry
