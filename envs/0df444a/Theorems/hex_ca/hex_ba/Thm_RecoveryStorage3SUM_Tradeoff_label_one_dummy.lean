-- Prove2me | Theorems.hex_ca.hex_ba.Thm_RecoveryStorage3SUM_Tradeoff_label_one_dummy
-- name    : RecoveryStorage3SUM.Tradeoff.label_one_dummy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:44:53.449026+00:00
-- url     : https://prove2.me/theorems/caba98fd-22a0-5c48-99e5-fe35610362db
-- title:
--   Claim 4.2: a label's preimage is in $\{j,j+p\}$, with at most one pair
-- statement:
--   A label has at most one dummy and one pair as preimages, from the proof of Claim 4.2, Section 4.1, p.10.
--
--   Let $p,N,j\in\mathbb N$ with $j<p$ and $N\le p$. Then
--
--   $$\{x\in[2p]:\ x\equiv j\ (\mathrm{mod}\ p)\}=\{j,\ j+p\},\qquad\bigl|\{x\in[2p]:\ x\equiv j\ (\mathrm{mod}\ p),\ x<N\}\bigr|\le1 .$$
--
--   In the padded self-map $G^{(k)}_i:[2p]\to[2p]$, the pairs of $A^{(k)}_i\times B$ occupy the first $N=n^2/L\le p$ points, and the remaining points are dummies. A marked pair or a dummy $x$ is sent to the label $p+(x\bmod p)$. So the preimage of a label $p+j$ lies in $\{j,j+p\}$. The point $j+p\ge N$ is a dummy, and at most one pair ($x=j$) can be diverted to that label. This is the statement '$f^{-1}(r)$ has at most two preimages (one dummy and one marked pair)'.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Claim 4.2 ('for r not in [p], f^{-1}(r) has at most two preimages (one dummy and one marked pair)'), p.10; definition of G_i^(k) and Figure 4, p.10

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Claim 4.2, p.10 ("`f⁻¹(r)` has at most two preimages (one dummy and one marked
pair)"): for a label `p + j` (`j < p`) the only domain points `x ∈ [2p]` with `x mod p = j` are
`j` and `j + p`; when the pairs occupy the first `N ≤ p` points, at most one of them (namely
`j`) is a pair, and `j + p` is a dummy. -/
theorem label_one_dummy (p N j : ℕ) (hj : j < p) (hN : N ≤ p) :
    (Finset.range (2 * p)).filter (fun x => x % p = j) = {j, j + p} ∧
      ((Finset.range (2 * p)).filter (fun x => x % p = j ∧ x < N)).card ≤ 1 := by sorry

end RecoveryStorage3SUM.Tradeoff
