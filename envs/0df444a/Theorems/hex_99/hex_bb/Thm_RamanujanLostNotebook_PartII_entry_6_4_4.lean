-- Prove2me | Theorems.hex_99.hex_bb.Thm_RamanujanLostNotebook_PartII_entry_6_4_4
-- name    : RamanujanLostNotebook.PartII.entry_6_4_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:28:18.223496+00:00
-- url     : https://prove2.me/theorems/99bb3e56-be50-47e3-83c6-16d539fde330
-- title:
--   Corrected residue-one minus residue-two expansion
-- statement:
--   Write (x;r)_k=∏_{j=0}^{k−1}(1−x r^j), (x;r)_∞=∏_{j≥0}(1−x r^j). All parameters are complex and |q|<1. s sums n≥0, bt sums all integers, fs(f,M) sums 0≤n<M; qp and ip denote these finite and infinite symbols. th(x,y)=∑_{j∈ℤ}x^{j(j+1)/2}y^{j(j−1)/2}; psi(q)=∑_{n≥0}q^{n(n+1)/2}, phi(q)=∑_{j∈ℤ}q^{j²}, ef(q)=(q;q)_∞, pt(a,q)=∑_{n≥0}a^nq^{n(n+1)/2}, omega=exp(2πi/3). In the displayed executable notation, lambda n: E means n↦E, ** means exponentiation, and // means exact integer division; //2 is exact at all specified indices. The Lean names qPoch, qPochInf, ramanujanTheta, thetaPhi, thetaPsi, eulerF, ch06PartialTheta, and ch06WarnaarKernel correspond to qp, ip, th, phi, psi, ef, pt, and wk respectively. Additional hypotheses, in explicit mathematical syntax: ∀ k : ℕ, qPoch ((-a) * (q ^ 2)) (q ^ 3) k ≠ 0. The identity is s(lambda n: (-1)**n*a**(2*n+1)*q**((n+1)*(3*n+2)//2)/qp(-a*q**2,q**3,n+1)) = s(lambda n: a**(3*n)*q**(3*n*(3*n+1)//2)*(1-a**2*q**(6*n+3)))/2-(pt(a,q)-3*a*q*pt(a**3,q**9))/2. All infinite families in this expression are summable or multipliable, as asserted in the conclusion. Differs from the printed source: We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. We replace the printed exponent (n+1)(3n+1)/2 by (n+1)(3n+2)/2. This is our reconciliation with the book’s substitution and (6.4.3), and with Entry 6.4.5; the former can be half-integral. Numerical evidence, not a proof. The independent pre-compile audit confirms the corrected exponent: printed maximum scaled residual 5.05e-1 versus corrected residual <1e-99 (numerical evidence, not a proof).
--
--   **Discrepancy from the printed source.** We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. We replace the printed exponent (n+1)(3n+1)/2 by (n+1)(3n+2)/2. This is our reconciliation with the book’s substitution and (6.4.3), and with Entry 6.4.5; the former can be half-integral. Numerical evidence, not a proof. The independent pre-compile audit confirms the corrected exponent: printed maximum scaled residual 5.05e-1 versus corrected residual <1e-99 (numerical evidence, not a proof).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.4.4, p. 131.

import Mathlib
import Definitions.hex_4e.hex_6a.Def_RamanujanLostNotebook_PartII_ch06_ch06PartialTheta
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_6_4_4 (q a : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch ((-a) * (q ^ 2)) (q ^ 3) k ≠ 0) :
    (Summable (fun n : ℕ => (((((-1) ^ n) * (a ^ ((2 * n) + 1))) * (q ^ (((n + 1) * ((3 * n) + 2)) / 2))) / (qPoch ((-a) * (q ^ 2)) (q ^ 3) (n + 1))))) ∧
    (Summable (fun n : ℕ => (((a ^ (3 * n)) * (q ^ (((3 * n) * ((3 * n) + 1)) / 2))) * (1 - ((a ^ 2) * (q ^ ((6 * n) + 3))))))) ∧
    (Summable (fun k : ℕ => a ^ k * q ^ (k * (k + 1) / 2))) ∧
    (Summable (fun k : ℕ => (a ^ 3) ^ k * (q ^ 9) ^ (k * (k + 1) / 2))) ∧
    ((∑' n : ℕ, (((((-1) ^ n) * (a ^ ((2 * n) + 1))) * (q ^ (((n + 1) * ((3 * n) + 2)) / 2))) / (qPoch ((-a) * (q ^ 2)) (q ^ 3) (n + 1)))) = (((∑' n : ℕ, (((a ^ (3 * n)) * (q ^ (((3 * n) * ((3 * n) + 1)) / 2))) * (1 - ((a ^ 2) * (q ^ ((6 * n) + 3)))))) / 2) - (((ch06PartialTheta a q) - (((3 * a) * q) * (ch06PartialTheta (a ^ 3) (q ^ 9)))) / 2))) := by sorry
end RamanujanLostNotebook.PartII
