-- Prove2me | Theorems.hex_69.hex_dd.Thm_RamanujanLostNotebook_PartII_entry_1_7_12
-- name    : RamanujanLostNotebook.PartII.entry_1_7_12
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:53.90283+00:00
-- url     : https://prove2.me/theorems/69ddbe22-bbef-4ef4-ba31-607628417a19
-- title:
--   Second Göllnitz–Gordon theta quotient
-- statement:
--   All analytic parameters are complex. Entry 1.7.12 (printed p. 37, PDF p. 48; notebook p. 41). For `‖q‖ < 1`, `∑_{n ≥ 0} (-1)^n (q; q^2)_n q^{n^2 + 2n} / (q^2; q^2)_n = ψ(q^4) / f(q^3, q^5)`. No denominator hypothesis is added: `(q^2; q^2)_n` and `f(q^3, q^5) = (-q^3; q^8)_∞ (-q^5; q^8)_∞ (q^8; q^8)_∞` cannot vanish for `‖q‖ < 1`.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.12, p. 37, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_12 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2 + 2 * n) / qPoch (q ^ 2) (q ^ 2) n) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2 + 2 * n) / qPoch (q ^ 2) (q ^ 2) n) =
      thetaPsi (q ^ 4) / ramanujanTheta (q ^ 3) (q ^ 5) := by sorry
end RamanujanLostNotebook.PartII
