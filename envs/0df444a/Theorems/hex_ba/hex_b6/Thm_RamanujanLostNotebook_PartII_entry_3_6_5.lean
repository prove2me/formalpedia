-- Prove2me | Theorems.hex_ba.hex_b6.Thm_RamanujanLostNotebook_PartII_entry_3_6_5
-- name    : RamanujanLostNotebook.PartII.entry_3_6_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:45.176528+00:00
-- url     : https://prove2.me/theorems/bab654a3-b6a4-4aa2-b9a0-3876e2f92371
-- title:
--   Corrected finite-residue theta identity
-- statement:
--   For complex q with 0<|q|<1 and every positive integer k, all the displayed series converge absolutely and
--   $(2\,\sum_{j=0}^{2k-1}(({-1}^{j}\,\sum_{z\in\mathbb Z}{q}^{k*z^2+j*z})\,\sum_{z\in\mathbb Z}\frac{{q}^{((2*k*z+j)*(2*k*z+j+1))/2-k*z^2-j*z}}{(1+{q}^{2*k*z+j})}))=({\varphi((-q))}^{2}\,\varphi((-{q}^{k})))$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used. Differs from the printed source: (3.6.8) is missing a factor 2 on its left side; we supply it. At k=1,q=1/5 the printed left is half the theta cube. This correction is ours, supported by the residue reindexing and the bilateral evaluation (3.6.7), with the k=1 reduction to (3.6.5) and numerical checks, not attributed to a published erratum. The formula is the editors’ reconstruction of a suggested generalization, not a verbatim manuscript assertion. We require q≠0 for its Laurent powers. The independent pre-compile audit confirms the missing factor 2 at k=1,2,3 and q=0.2,-0.55,0.3+0.4i: maximum printed residual 6.023110 and maximum corrected residual 1.448909e-70, with minimum corrected agreement 70.208 digits. These finite-cutoff numerical comparisons are evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: (3.6.8) is missing a factor 2 on its left side; we supply it. At k=1,q=1/5 the printed left is half the theta cube. This correction is ours, supported by the residue reindexing and the bilateral evaluation (3.6.7), with the k=1 reduction to (3.6.5) and numerical checks, not attributed to a published erratum. The formula is the editors’ reconstruction of a suggested generalization, not a verbatim manuscript assertion. We require q≠0 for its Laurent powers. The independent pre-compile audit confirms the missing factor 2 at k=1,2,3 and q=0.2,-0.55,0.3+0.4i: maximum printed residual 6.023110 and maximum corrected residual 1.448909e-70, with minimum corrected agreement 70.208 digits. These finite-cutoff numerical comparisons are evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.6.5, p. 78, eq. (3.6.8).

import Mathlib
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_3_6_5 (q : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (k : ℕ) (hk : 0 < k) :
    (∀ j ∈ Finset.range (2 * k), Summable (fun z : ℤ => (q ^ ((k : ℤ)*z^2+(j : ℤ)*z))) ∧ Summable (fun z : ℤ => ((q ^ (((2*(k : ℤ)*z+(j : ℤ))*(2*(k : ℤ)*z+(j : ℤ)+1))/2-(k : ℤ)*z^2-(j : ℤ)*z)) / ((1 : ℂ) + (q ^ (2*(k : ℤ)*z+(j : ℤ))))))) ∧
    ((2 : ℂ) * (∑ j ∈ Finset.range (2 * k), ((((-1 : ℂ) ^ (j)) * (∑' z : ℤ, (q ^ ((k : ℤ)*z^2+(j : ℤ)*z)))) * (∑' z : ℤ, ((q ^ (((2*(k : ℤ)*z+(j : ℤ))*(2*(k : ℤ)*z+(j : ℤ)+1))/2-(k : ℤ)*z^2-(j : ℤ)*z)) / ((1 : ℂ) + (q ^ (2*(k : ℤ)*z+(j : ℤ))))))))) =
      (((thetaPhi (-q)) ^ (2)) * (thetaPhi (-(q ^ (k))))) := by sorry
end RamanujanLostNotebook.PartII
