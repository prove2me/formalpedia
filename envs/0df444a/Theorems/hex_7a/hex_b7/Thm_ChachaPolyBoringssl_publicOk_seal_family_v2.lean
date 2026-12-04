-- Prove2me | Theorems.hex_7a.hex_b7.Thm_ChachaPolyBoringssl_publicOk_seal_family_v2
-- name    : ChachaPolyBoringssl.publicOk_seal_family_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:27:36.01909+00:00
-- url     : https://prove2.me/theorems/7ab7cb23-b652-56ef-aa5d-16b3e845a5f3
-- title:
--   aead.h, the seal functions — sealv, seal_scatter and seal compute the RFC 8439 ciphertext and tag, or fail with zeroed outputs
-- statement:
--   For each AEAD $k \in \{$`.chacha`, `.xchacha`$\}$, three exports meet their contracts under `publicOk` with the library-state representation `repC` (bundle `ChachaPolyBoringssl_AeadSpecV2`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition with every byte it owns or reads below $2^{48}$, each returns with its postcondition, the stack pointer and callee-saved registers restored and the frame untouched, or, when the call fails on a thread that has no error state yet, the process ends for lack of memory.
--
--   Common to the three. Ghost: the context (576 bytes $c$, key, tag length $tl$, read-only or owned), the buffers, where the nonce and the AD lie (`ArgAt`), the nonce, the error state $q$ (`ErrQ`: `none` while the thread has none, else `some` of its queue). **Before:** $c$ at `ctx` (`x0`, owned or read-only) with `CtxOk env.pl k key tl c` (the `aead` pointer $k$'s table, `state[0..32)` the 32-byte key, the `tag_len` byte $tl$, $1 \le tl \le 16$); the extra input, the nonce and the AAD each owned or read-only on its own (`own`), or, for `seal` and `seal_scatter` (the extra input: `seal_scatter`), inside the output region (`out` for `seal_scatter`; `inside`: the entry memory holds them there, `ReadInside`); every output and length cell owned; stack arguments as owned 8-byte words at `sp`; `libState repC env q`; all owned or read-only regions disjoint except an input and its output, which are in place (equal addresses), separate, or overlapping (in one owned buffer, at different addresses, the first $n$ bytes of each meeting). $(ct, tag)$ = `k.encrypt key nonce aad p`: `aeadEncrypt` (RFC 8439) for `.chacha`, `xaeadEncrypt` (AEAD_XChaCha20_Poly1305) for `.xchacha`. `sealErr k room tl nl total` is, for `.chacha` in this order, `room` $< tl$: `CIPHER_R_BUFFER_TOO_SMALL`; `nl` $\ne 12$: `CIPHER_R_UNSUPPORTED_NONCE_SIZE`; `total` $\ge 2^{38} - 64$: `CIPHER_R_TOO_LARGE`; for `.xchacha`, `nl` $\ne 24$: `CIPHER_R_UNSUPPORTED_NONCE_SIZE` first, then the room and the length. On every failure `w0` $= 0$ and the error $e$ is pushed (`libPushed repC env q e`); on success `w0` $= 1$ and the error state is still $q$. The context, arrays and stack words, and the extra input, nonce and AAD lying on their own, are handed back. For `sealv` the contract lists no region an argument may lie `inside`, so `inside` holds there only of an empty nonce or AAD.
--
--   `EVP_AEAD_CTX_sealv(ctx, iovec, num_iovec, out_tag, out_tag_len, max_out_tag_len, nonce, nonce_len, aadvec, num_aadvec)` (`ctxSealvSpec`, frame 5,520 bytes; `aadvec`, `num_aadvec` on the stack):
--   - **Before:** the iovec array at `x1` holding `{out, in, len}` for each of the `x2` iovecs, each with `len` input bytes and `len` output bytes; the AAD array holding `{in, len}` for each chunk; `x5` $= |t|$ bytes $t$ at `out_tag` (`x3`); 8 bytes at `out_tag_len` (`x4`); `x7` nonce bytes at `x6`.
--   - **After:** with $p$ the inputs concatenated and the AAD the chunks concatenated: $ct$ in the outputs cut like the inputs; the first $tl$ bytes of $tag$ followed by $t$ from byte $tl$ on at `out_tag`; $tl$ at `out_tag_len`.
--   - **Fails** (`ctxSealvErr`): the input lengths or the AD chunk lengths add up to $2^{64}$ or more (`VecG.Sized` fails; possible only with read-only chunks sharing memory): `CIPHER_R_TOO_LARGE`; some iovec's input and output overlap: `CIPHER_R_OUTPUT_ALIASES_INPUT`; otherwise `sealErr k |t| tl |nonce| |p|`. Every output and all of `out_tag` zero, 0 at `out_tag_len`.
--
--   `EVP_AEAD_CTX_seal_scatter(ctx, out, out_tag, out_tag_len, max_out_tag_len, nonce, nonce_len, in, in_len, extra_in, extra_in_len, ad, ad_len)` (`ctxSealScatterSpec`, frame 5,664 bytes; the last five on the stack):
--   - **Before:** $n$ = `in_len` input bytes $x$ at `in` (`x7`) and $n$ output bytes at `out` (`x1`); `x4` $= |t|$ bytes $t$ at `out_tag` (`x2`); 8 bytes at `out_tag_len` (`x3`); `x6` nonce bytes at `x5`; `extra_in_len` $= e$ bytes $xs$ at `extra_in`; `ad_len` bytes of AD at `ad`.
--   - **After:** $(ct, tag)$ for the plaintext $x \mathbin{+\!\!+} xs$: the first $n$ bytes of $ct$ at `out`; at `out_tag`, the other $e$ bytes of $ct$, the first $tl$ bytes of $tag$, then $t$ from byte $e + tl$ on; $e + tl$ at `out_tag_len`.
--   - **Fails** (`ctxScatterErr`): $|t| < e$: `CIPHER_R_BUFFER_TOO_SMALL`; overlapping input and output: `CIPHER_R_OUTPUT_ALIASES_INPUT`; otherwise `sealErr k (|t| - e) tl |nonce| (n + e)`. $n$ zero bytes at `out`, all of `out_tag` zero, 0 at `out_tag_len`.
--
--   `EVP_AEAD_CTX_seal(ctx, out, out_len, max_out_len, nonce, nonce_len, in, in_len, ad, ad_len)` (`ctxSealSpec`, frame 5,632 bytes; `ad`, `ad_len` on the stack):
--   - **Before:** $n$ = `in_len` (`x7`) bytes $x$ at `in` (`x6`); with $m$ = `max_out_len` (`x3`), an output region at `out` (`x1`) of $m$ bytes, or $\max(n, m)$ in place; 8 bytes at `out_len` (`x2`); `x5` nonce bytes at `x4`; `ad_len` bytes of AD at `ad`; the nonce and the AD each on its own or inside the output region.
--   - **After:** at `out`, $ct$, the first $tl$ bytes of $tag$ (both computed over the nonce and the AD as they were on entry), then the region's other bytes kept; $n + tl$ at `out_len`.
--   - **Fails** (`ctxSealErr`): $m < n$: `CIPHER_R_BUFFER_TOO_SMALL`; overlapping input and output: `CIPHER_R_OUTPUT_ALIASES_INPUT`; otherwise `sealErr k (m - n) tl |nonce| n`. The first $m$ bytes at `out` zero (the rest of the region kept), 0 at `out_len`.
--
--   The release build checks only each input against its own output; for `sealv`, that `out_tag`, the nonce, the AAD and different iovecs do not alias the outputs, which the header requires, is a precondition of the contract. For `seal` and `seal_scatter` the header constrains only `in` and `out` (and, for `seal_scatter`, forbids aliasing of `out_tag`), and the contracts admit the nonce, the AD and `seal_scatter`'s extra input inside `out`. An input meeting `seal`'s output region only past its first $n$ bytes is in none of the three layouts, so it is excluded. A plaintext of exactly $2^{38} - 64$ bytes, RFC 8439's maximum, is refused.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h (EVP_AEAD_CTX_sealv, EVP_AEAD_CTX_seal_scatter, EVP_AEAD_CTX_seal)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.publicOk_seal_family_v2 :
    ∀ k : Kind,
      publicOk "EVP_AEAD_CTX_sealv" (ctxSealvSpec (fr "EVP_AEAD_CTX_sealv") repC k) ∧
      publicOk "EVP_AEAD_CTX_seal_scatter" (ctxSealScatterSpec (fr "EVP_AEAD_CTX_seal_scatter") repC k) ∧
      publicOk "EVP_AEAD_CTX_seal" (ctxSealSpec (fr "EVP_AEAD_CTX_seal") repC k) := by
  sorry
