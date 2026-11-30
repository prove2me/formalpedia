-- Prove2me | Theorems.hex_d8.hex_12.Thm_IOM_ghash_nil_eq_sum
-- name    : IOM.ghash_nil_eq_sum
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T11:25:34.514068+00:00
-- url     : https://prove2.me/theorems/d812c7f9-7c03-465a-a334-faf5ebadb02d
-- title:
--   §3 — GHASH of a nonce is a polynomial in L
-- statement:
--   Let $N$ be a nonce in GCM's domain, $1 \le |N| \le 2^{64} - 1$, with $|N| \ne 96$, and let $L$ be any 128-bit block. Let $X = (X[1], \ldots, X[x])$ be the string $N \,\|\, 0^{128|N|_{128} - |N|} \,\|\, \mathsf{str}_{128}(|N|)$ cut into 128-bit blocks. Then
--   $$\mathsf{GHASH}_L(\varepsilon, N) = X[1] \cdot L^x \oplus X[2] \cdot L^{x-1} \oplus \cdots \oplus X[x] \cdot L,$$
--   with the products and powers in $\mathrm{GF}(2^{128})$.
--
--   The hypothesis $1 \le |N| \le 2^{64} - 1$ is GCM's domain for nonces (p. 3), which the remark leaves implicit.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 3, §3, the remark on GHASH_L(ε, N)

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem ghash_nil_eq_sum (L : Block) (N : Bits) (hN : ValidNonce N) (h96 : N.length ≠ 96) :
    let X := (N ++ zeros (128 * blockLen 128 N - N.length) ++ str 128 N.length).toChunks 128
    ghash L [] N =
      (X.zipIdx.map fun p => gmul (Block.ofBits p.1) (gpow L (X.length - p.2))).foldl (· ^^^ ·) 0 := by
  sorry

end IOM
