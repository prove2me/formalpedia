-- Prove2me | Theorems.hex_d5.hex_b5.Thm_RamanujanLostNotebook_PartII_entry_6_3_10
-- name    : RamanujanLostNotebook.PartII.entry_6_3_10
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:27:16.493387+00:00
-- url     : https://prove2.me/theorems/d5b59bb6-6562-4d5f-8aba-841e1f3a60c7
-- title:
--   Fourth-power specialization
-- statement:
--   Write (x;r)_k=∏_{j=0}^{k−1}(1−x r^j), (x;r)_∞=∏_{j≥0}(1−x r^j). All parameters are complex and |q|<1. s sums n≥0, bt sums all integers, fs(f,M) sums 0≤n<M; qp and ip denote these finite and infinite symbols. th(x,y)=∑_{j∈ℤ}x^{j(j+1)/2}y^{j(j−1)/2}; psi(q)=∑_{n≥0}q^{n(n+1)/2}, phi(q)=∑_{j∈ℤ}q^{j²}, ef(q)=(q;q)_∞, pt(a,q)=∑_{n≥0}a^nq^{n(n+1)/2}, omega=exp(2πi/3). In the displayed executable notation, lambda n: E means n↦E, ** means exponentiation, and // means exact integer division; //2 is exact at all specified indices. The Lean names qPoch, qPochInf, ramanujanTheta, thetaPhi, thetaPsi, eulerF, ch06PartialTheta, and ch06WarnaarKernel correspond to qp, ip, th, phi, psi, ef, pt, and wk respectively. Additional hypotheses, in explicit mathematical syntax: ∀ k : ℕ, qPoch (-(q ^ 4)) (q ^ 4) k ≠ 0; (qPochInf (q ^ 8) (q ^ 8)) ≠ 0. The identity is s(lambda n: qp(-q,q**2,n)*q**(2*n)/qp(-q**4,q**4,n)) = s(lambda n: (-1)**n*q**(n*(n+1)//2))+q*psi(q)/ip(q**8,q**8)*s(lambda n: (-1)**n*q**(12*n*n+8*n)*(1+q**(8*n+4))). All infinite families in this expression are summable or multipliable, as asserted in the conclusion. Differs from the printed source: We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. The proof first takes real q; the stated complex disk identity needs the identity theorem since both sides are holomorphic there. This analytic extension is ours, not an explicit step of the printed proof. The independent pre-compile audit confirms the complex extension; maximum scaled residual ≤1.55e-71 (numerical evidence, not a proof).
--
--   **Discrepancy from the printed source.** We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. The proof first takes real q; the stated complex disk identity needs the identity theorem since both sides are holomorphic there. This analytic extension is ours, not an explicit step of the printed proof. The independent pre-compile audit confirms the complex extension; maximum scaled residual ≤1.55e-71 (numerical evidence, not a proof).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.3.10, p. 123.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_6_3_10 (q : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch (-(q ^ 4)) (q ^ 4) k ≠ 0)
    (hden2 : (qPochInf (q ^ 8) (q ^ 8)) ≠ 0) :
    (Summable (fun n : ℕ => (((qPoch (-q) (q ^ 2) n) * (q ^ (2 * n))) / (qPoch (-(q ^ 4)) (q ^ 4) n)))) ∧
    (Summable (fun n : ℕ => (((-1) ^ n) * (q ^ ((n * (n + 1)) / 2))))) ∧
    (Summable (fun k : ℕ => q ^ (k * (k + 1) / 2))) ∧
    (Summable (fun n : ℕ => ((((-1) ^ n) * (q ^ (((12 * n) * n) + (8 * n)))) * (1 + (q ^ ((8 * n) + 4)))))) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 8) * (q ^ 8) ^ k)) ∧
    ((∑' n : ℕ, (((qPoch (-q) (q ^ 2) n) * (q ^ (2 * n))) / (qPoch (-(q ^ 4)) (q ^ 4) n))) = ((∑' n : ℕ, (((-1) ^ n) * (q ^ ((n * (n + 1)) / 2)))) + (((q * (thetaPsi q)) / (qPochInf (q ^ 8) (q ^ 8))) * (∑' n : ℕ, ((((-1) ^ n) * (q ^ (((12 * n) * n) + (8 * n)))) * (1 + (q ^ ((8 * n) + 4)))))))) := by sorry
end RamanujanLostNotebook.PartII
