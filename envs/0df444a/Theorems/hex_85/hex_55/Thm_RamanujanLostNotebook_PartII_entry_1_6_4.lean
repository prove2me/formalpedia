-- Prove2me | Theorems.hex_85.hex_55.Thm_RamanujanLostNotebook_PartII_entry_1_6_4
-- name    : RamanujanLostNotebook.PartII.entry_1_6_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:57.084893+00:00
-- url     : https://prove2.me/theorems/855507c6-a4a1-4f2f-8ada-6a5e11fbb880
-- title:
--   Geometric and Gaussian series equality
-- statement:
--   All analytic parameters are complex. Entry 1.6.4, equation (1.6.2) (printed p. 25 / PDF p. 36; lost notebook p. 38): for `‖a q‖ < 1` and `‖q‖ < 1`, `∑ (-aq)^n/(-aq^2;q^2)_n = ∑ (-1)^n a^n q^{n(n+1)/2}/(-aq;q)_n`, both series converging. The printed bound `|aq| < 1` is kept; it already forces every denominator factor `1 + a q^{j+1}` to be nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.6.4, p. 25, eq. (1.6.2).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_1_6_4 (a q : ℂ) (hq : ‖q‖ < 1) (ha : ‖a * q‖ < 1) :
    Summable (fun n : ℕ => (-(a * q)) ^ n / qPoch (-(a * q ^ 2)) (q ^ 2) n) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2) / qPoch (-(a * q)) q n) ∧
    (∑' n : ℕ, (-(a * q)) ^ n / qPoch (-(a * q ^ 2)) (q ^ 2) n) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2) / qPoch (-(a * q)) q n) := by sorry
end RamanujanLostNotebook.PartII
