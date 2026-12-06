-- Prove2me | Theorems.hex_83.hex_1a.Thm_RamanujanLostNotebook_PartI_entry_12_3_7
-- name    : RamanujanLostNotebook.PartI.entry_12_3_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:31:48.157522+00:00
-- url     : https://prove2.me/theorems/831a9025-99a6-4888-b934-32060037f9ba
-- title:
--   Sextic dissection of three quadratic q-series
-- statement:
--   Let q be complex with |q|<1, and let a be a nonzero complex number. Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k); qPochInf(x,b)=∏_{k≥0}(1−x b^k). Assume ∀ n : ℕ, ((qPoch (((-a) * q)) ((q ^ 6)) ((n + 1))) * (qPoch (((-(q ^ 5)) / a)) ((q ^ 6)) ((n + 1)))) ≠ 0; ∀ n : ℕ, ((qPoch (((-q) / a)) ((q ^ 6)) ((n + 1))) * (qPoch (((-a) * (q ^ 5))) ((q ^ 6)) ((n + 1)))) ≠ 0; ∀ n : ℕ, ((qPoch (((-a) * (q ^ 3))) ((q ^ 6)) ((n + 1))) * (qPoch (((-(q ^ 3)) / a)) ((q ^ 6)) ((n + 1)))) ≠ 0; (((qPochInf ((q ^ 6)) ((q ^ 6))) * (qPochInf (((-a) * q)) ((q ^ 2)))) * (qPochInf (((-q) / a)) ((q ^ 2)))) ≠ 0. Put s0(n)=((q ^ (((6 * (n ^ 2)) + (6 * n)) + 1)) / ((qPoch (((-a) * q)) ((q ^ 6)) ((n + 1))) * (qPoch (((-(q ^ 5)) / a)) ((q ^ 6)) ((n + 1))))) (n∈ℕ); s1(n)=((q ^ (((6 * (n ^ 2)) + (6 * n)) + 1)) / ((qPoch (((-q) / a)) ((q ^ 6)) ((n + 1))) * (qPoch (((-a) * (q ^ 5))) ((q ^ 6)) ((n + 1))))) (n∈ℕ); s2(n)=((q ^ (((6 * (n ^ 2)) + (6 * n)) + 2)) / ((qPoch (((-a) * (q ^ 3))) ((q ^ 6)) ((n + 1))) * (qPoch (((-(q ^ 3)) / a)) ((q ^ 6)) ((n + 1))))) (n∈ℕ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, (((1 - (a * S0)) - (S1 / a)) - S2) = (((qPochInf ((q ^ 2)) ((q ^ 2))) ^ 2) / (((qPochInf ((q ^ 6)) ((q ^ 6))) * (qPochInf (((-a) * q)) ((q ^ 2)))) * (qPochInf (((-q) / a)) ((q ^ 2))))). Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it. The manuscript variables are changed and the identity divided by 1+aq before the book prints (12.3.15), as explained on p.269; the printed normalization is retained.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it. The manuscript variables are changed and the identity divided by 1+aq before the book prints (12.3.15), as explained on p.269; the printed normalization is retained.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.7, p. 270, eq. (12.3.15).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_12_3_7 (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch (((-a) * q)) ((q ^ 6)) ((n + 1))) * (qPoch (((-(q ^ 5)) / a)) ((q ^ 6)) ((n + 1)))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch (((-q) / a)) ((q ^ 6)) ((n + 1))) * (qPoch (((-a) * (q ^ 5))) ((q ^ 6)) ((n + 1)))) ≠ 0)
    (hd2 : ∀ n : ℕ, ((qPoch (((-a) * (q ^ 3))) ((q ^ 6)) ((n + 1))) * (qPoch (((-(q ^ 3)) / a)) ((q ^ 6)) ((n + 1)))) ≠ 0)
    (hd3 : (((qPochInf ((q ^ 6)) ((q ^ 6))) * (qPochInf (((-a) * q)) ((q ^ 2)))) * (qPochInf (((-q) / a)) ((q ^ 2)))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => ((q ^ (((6 * (n ^ 2)) + (6 * n)) + 1)) / ((qPoch (((-a) * q)) ((q ^ 6)) ((n + 1))) * (qPoch (((-(q ^ 5)) / a)) ((q ^ 6)) ((n + 1)))))
    let s1 : ℕ → ℂ := fun n => ((q ^ (((6 * (n ^ 2)) + (6 * n)) + 1)) / ((qPoch (((-q) / a)) ((q ^ 6)) ((n + 1))) * (qPoch (((-a) * (q ^ 5))) ((q ^ 6)) ((n + 1)))))
    let s2 : ℕ → ℂ := fun n => ((q ^ (((6 * (n ^ 2)) + (6 * n)) + 2)) / ((qPoch (((-a) * (q ^ 3))) ((q ^ 6)) ((n + 1))) * (qPoch (((-(q ^ 3)) / a)) ((q ^ 6)) ((n + 1)))))
    Summable s0 ∧ Summable s1 ∧ Summable s2 ∧
      (((1 - (a * (∑' n : ℕ, s0 n))) - ((∑' n : ℕ, s1 n) / a)) - (∑' n : ℕ, s2 n)) = (((qPochInf ((q ^ 2)) ((q ^ 2))) ^ 2) / (((qPochInf ((q ^ 6)) ((q ^ 6))) * (qPochInf (((-a) * q)) ((q ^ 2)))) * (qPochInf (((-q) / a)) ((q ^ 2))))) := by sorry
end RamanujanLostNotebook.PartI
