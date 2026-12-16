-- Prove2me | Theorems.hex_6d.hex_1a.Thm_RamanujanLostNotebook_PartII_entry_1_7_8
-- name    : RamanujanLostNotebook.PartII.entry_1_7_8
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:13.047876+00:00
-- url     : https://prove2.me/theorems/6d1a8524-086a-4bee-a0fc-f8f28b72cd91
-- title:
--   A second general-theta and phi quotient
-- statement:
--   All analytic parameters are complex. Entry 1.7.8, (1.7.15) (printed p. 34, lost notebook p. 35). For `‖q‖ < 1`, `Σ_{n≥0} (-q; q^2)_n q^{n(n+1)/2} / ((q; q)_n (q; q^2)_{n+1}) = f(-q^3, -q^5) / φ(-q)`, with `f(a, b)` from (1.4.8) (`ramanujanTheta`) and `φ(-q)` from (1.4.9) (`thetaPhi (-q)`). Summability of the series is part of the conclusion.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.8, p. 34, eq. (1.7.15).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_8 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-q) (q ^ 2) n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) (n + 1))) ∧
    (∑' n : ℕ, qPoch (-q) (q ^ 2) n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch q (q ^ 2) (n + 1))) =
      ramanujanTheta (-(q ^ 3)) (-(q ^ 5)) / thetaPhi (-q) := by sorry
end RamanujanLostNotebook.PartII
