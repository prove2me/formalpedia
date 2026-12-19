-- Prove2me | Theorems.hex_b3.hex_95.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_FirstRange_cyclic_hlawka
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.FirstRange.cyclic_hlawka
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T07:13:02.711479+00:00
-- url     : https://prove2.me/theorems/b395c245-2df1-563d-afdf-18655a2c5c5a
-- title:
--   cyclic_hlawka
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.FirstRange.cyclic_hlawka.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/FirstRange.lean; Git blob b340edc68724c52a68f6b6635ca6e7abf6fa8de9; source SHA-256 eb6181c8f1037db58de592cab21d296d3b13c392425c352f6f91c95bb630f4ad; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.FirstRange
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.FirstRange.cyclic_hlawka {p : ℝ} (hp : criticalExponent ≤ p) (hpTop : p ≤ 16/5) (n : ℕ) :
    _root_.HlawkaSchatten.HasHlawkaConstant (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p : (Fin n → ℝ) → ℝ) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.FirstRange
