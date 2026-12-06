-- Prove2me | Theorems.hex_9b.hex_e1.Thm_RamanujanLostNotebook_PartI_entry_12_5_2
-- name    : RamanujanLostNotebook.PartI.entry_12_5_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:31:56.018276+00:00
-- url     : https://prove2.me/theorems/9be16712-8891-4db3-b7e5-36edac9cb17d
-- title:
--   Two mock theta series sum to a classical theta quotient
-- statement:
--   Let q be complex with |q|<1. Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k); thetaPhi(t)=∑_{k∈ℤ}t^(k²); thetaPsi(t)=∑_{k≥0}t^(k(k+1)/2). Assume ∀ n : ℕ, (qPoch ((-(q ^ 4))) ((q ^ 4)) (n)) ≠ 0; ∀ n : ℕ, (qPoch ((-(q ^ 2))) ((q ^ 4)) ((n + 1))) ≠ 0; (thetaPsi ((-(q ^ 2)))) ≠ 0. Put s0(n)=(((qPoch ((-(q ^ 2))) ((q ^ 4)) (n)) * (q ^ (2 * (n ^ 2)))) / ((qPoch ((-(q ^ 4))) ((q ^ 4)) (n)) ^ 2)) (n∈ℕ); s1(n)=(((qPoch ((-q)) (q) ((2 * n))) * (q ^ (n + 1))) / (qPoch ((-(q ^ 2))) ((q ^ 4)) ((n + 1)))) (n∈ℕ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, (S0 + (4 * S1)) = (((thetaPhi (q)) ^ 2) / (thetaPsi ((-(q ^ 2))))). Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.5.2, p. 280, eq. (12.5.2).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_12_5_2 (q : ℂ) (hq : ‖q‖ < 1)
    (hd0 : ∀ n : ℕ, (qPoch ((-(q ^ 4))) ((q ^ 4)) (n)) ≠ 0)
    (hd1 : ∀ n : ℕ, (qPoch ((-(q ^ 2))) ((q ^ 4)) ((n + 1))) ≠ 0)
    (hd2 : (thetaPsi ((-(q ^ 2)))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((qPoch ((-(q ^ 2))) ((q ^ 4)) (n)) * (q ^ (2 * (n ^ 2)))) / ((qPoch ((-(q ^ 4))) ((q ^ 4)) (n)) ^ 2))
    let s1 : ℕ → ℂ := fun n => (((qPoch ((-q)) (q) ((2 * n))) * (q ^ (n + 1))) / (qPoch ((-(q ^ 2))) ((q ^ 4)) ((n + 1))))
    Summable s0 ∧ Summable s1 ∧
      ((∑' n : ℕ, s0 n) + (4 * (∑' n : ℕ, s1 n))) = (((thetaPhi (q)) ^ 2) / (thetaPsi ((-(q ^ 2))))) := by sorry
end RamanujanLostNotebook.PartI
