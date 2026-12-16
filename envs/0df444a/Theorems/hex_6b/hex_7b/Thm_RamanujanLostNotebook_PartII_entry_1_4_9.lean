-- Prove2me | Theorems.hex_6b.hex_7b.Thm_RamanujanLostNotebook_PartII_entry_1_4_9
-- name    : RamanujanLostNotebook.PartII.entry_1_4_9
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:40.292966+00:00
-- url     : https://prove2.me/theorems/6b7b1e1c-bd10-4ea3-810b-e1f9de48587d
-- title:
--   Theta-weighted quadratic series
-- statement:
--   All analytic parameters are complex. Entry 1.4.9 ((1.4.14), printed p. 18, lost notebook p. 10). For `‖q‖ < 1`, `φ(-q) ∑_{n ≥ 0} q^{n(n+1)/2} / (q; q)_n^2 = ∑_{n ≥ 0} (-1)^n q^{n(n+1)/2} / (q^2; q^2)_n`, where `φ(-q) = ∑_{n ∈ ℤ} (-1)^n q^{n^2}` is the book's (1.4.9), i.e. `thetaPhi (-q)`. All denominators are nonzero for `‖q‖ < 1`; the three series (including the bilateral series defining `φ(-q)`) are asserted summable.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.9, p. 18, eq. (1.4.14).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_9 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ => (-q) ^ (n.natAbs ^ 2)) ∧
    Summable (fun n : ℕ => q ^ (n * (n + 1) / 2) / qPoch q q n ^ 2) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
    thetaPhi (-q) * (∑' n : ℕ, q ^ (n * (n + 1) / 2) / qPoch q q n ^ 2) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) := by sorry
end RamanujanLostNotebook.PartII
