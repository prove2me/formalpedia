-- Prove2me | Theorems.hex_7c.hex_de.Thm_RamanujanLostNotebook_PartI_entry_12_3_6
-- name    : RamanujanLostNotebook.PartI.entry_12_3_6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:31:58.372646+00:00
-- url     : https://prove2.me/theorems/7cde6296-e0bb-4d23-adce-1477bc4876c1
-- title:
--   Cubic mock theta identity at unit parameter
-- statement:
--   Let q be complex with |q|<1. Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k); qPochInf(x,b)=∏_{k≥0}(1−x b^k); thetaPhi(t)=∑_{k∈ℤ}t^(k²). Assume ∀ n : ℕ, (qPoch ((-(q ^ 3))) ((q ^ 3)) (n)) ≠ 0; ∀ n : ℕ, ((qPoch ((-q)) ((q ^ 3)) ((n + 1))) * (qPoch ((-(q ^ 2))) ((q ^ 3)) ((n + 1)))) ≠ 0; (qPochInf ((q ^ 3)) ((q ^ 3))) ≠ 0. Put s0(n)=((q ^ (3 * (n ^ 2))) / ((qPoch ((-(q ^ 3))) ((q ^ 3)) (n)) ^ 2)) (n∈ℕ); s1(n)=((q ^ (((3 * (n ^ 2)) + (3 * n)) + 1)) / ((qPoch ((-q)) ((q ^ 3)) ((n + 1))) * (qPoch ((-(q ^ 2))) ((q ^ 3)) ((n + 1))))) (n∈ℕ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, S0 = ((4 * S1) + (((thetaPhi ((-q))) ^ 2) / (qPochInf ((q ^ 3)) ((q ^ 3))))). Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.6, p. 269, eq. (12.3.12).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_12_3_6 (q : ℂ) (hq : ‖q‖ < 1)
    (hd0 : ∀ n : ℕ, (qPoch ((-(q ^ 3))) ((q ^ 3)) (n)) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch ((-q)) ((q ^ 3)) ((n + 1))) * (qPoch ((-(q ^ 2))) ((q ^ 3)) ((n + 1)))) ≠ 0)
    (hd2 : (qPochInf ((q ^ 3)) ((q ^ 3))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => ((q ^ (3 * (n ^ 2))) / ((qPoch ((-(q ^ 3))) ((q ^ 3)) (n)) ^ 2))
    let s1 : ℕ → ℂ := fun n => ((q ^ (((3 * (n ^ 2)) + (3 * n)) + 1)) / ((qPoch ((-q)) ((q ^ 3)) ((n + 1))) * (qPoch ((-(q ^ 2))) ((q ^ 3)) ((n + 1)))))
    Summable s0 ∧ Summable s1 ∧
      (∑' n : ℕ, s0 n) = ((4 * (∑' n : ℕ, s1 n)) + (((thetaPhi ((-q))) ^ 2) / (qPochInf ((q ^ 3)) ((q ^ 3))))) := by sorry
end RamanujanLostNotebook.PartI
