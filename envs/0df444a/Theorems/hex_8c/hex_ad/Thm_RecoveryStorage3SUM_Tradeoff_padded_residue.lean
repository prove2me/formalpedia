-- Prove2me | Theorems.hex_8c.hex_ad.Thm_RecoveryStorage3SUM_Tradeoff_padded_residue
-- name    : RecoveryStorage3SUM.Tradeoff.padded_residue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:42:37.587717+00:00
-- url     : https://prove2.me/theorems/8cad4505-e628-4d8a-9674-e7f4dd51005e
-- title:
--   Padded map: $G(x)=r<p$ iff $x$ is an unmarked pair with sum $\equiv r$
-- statement:
--   Preimages of residues under the padded map: Section 4.1 (definition of $G^{(k)}_i$, p.10) and Observation 4.5 (p.12).
--
--   Let $p\ge1$, let $N=n^2/L$, and let $x\mapsto(a_x,b_x)$ identify the first $N$ points of $[2p]$ with the pairs of $A^{(k)}_i\times B$. The padded map is
--
--   $$G(x)=\begin{cases}(a_x+b_x)\bmod p,& x<N\text{ and }a_x+b_x\notin C^\star,\\ p+(x\bmod p),&\text{otherwise.}\end{cases}$$
--
--   For every residue $r<p$,
--
--   $$G(x)=r\iff x<N,\quad a_x+b_x\notin C^\star,\quad (a_x+b_x)\bmod p=r.$$
--
--   Thus the preimage of a residue $r$ is exactly the set of unmarked pairs of $A^{(k)}_i\times B$ in the residue class of $r$, namely $M_r\cap(A^{(k)}_i\times B)$. Marked pairs and dummies are sent to the label range $[p,2p)$, which residue queries never touch. This is the fact used in Observation 4.5 and Claim 4.2.
--
--   **Formalization Note** The pair enumeration is an arbitrary function $e:\mathbb N\to\mathbb Z^2$, and $G(x)$ is computed in $\mathbb Z$ with the integer `%`.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1 (definition of G_i^(k) and Figure 4), p.10; Observation 4.5, p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 4.1 (definition of `G_i^{(k)}`, p.10) and Observation 4.5 (p.12): the padded map sends
`x` to `(a_x + b_x) mod p` if `x < n²/L` and the pair `(a_x, b_x)` is unmarked, and to `p + (x mod p)`
otherwise. Its value is a residue `r < p` exactly when `x` encodes an unmarked pair whose sum is
congruent to `r`, i.e. the preimage of `r` is the set of unmarked pairs in the residue class `r`. -/
theorem padded_residue (p N : ℕ) (hp : 0 < p) (e : ℕ → ℤ × ℤ) (Cstar : Finset ℤ) (x r : ℕ)
    (hr : r < p) :
    (if x < N ∧ (e x).1 + (e x).2 ∉ Cstar then ((e x).1 + (e x).2) % (p : ℤ)
        else ((p + x % p : ℕ) : ℤ)) = (r : ℤ) ↔
      x < N ∧ (e x).1 + (e x).2 ∉ Cstar ∧ ((e x).1 + (e x).2) % (p : ℤ) = r := by sorry

end RecoveryStorage3SUM.Tradeoff
