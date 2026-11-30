-- Prove2me | Theorems.hex_91.hex_34.Thm_LateralTheory_DivDb_MatrixUnitConstruction_sand_right
-- name    : LateralTheory.DivDb.MatrixUnitConstruction.sand_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:49:23.063255+00:00
-- url     : https://prove2.me/theorems/91348d3a-a034-4a22-b3c3-c2401bb9a4dd
-- title:
--   Matrix Unit Construction: sand right
-- statement:
--   The Matrix Unit Construction construction uses the sand right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MatUnitsOf.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MatUnitsOf.lean#L28-L30

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_25.hex_40.Def_Development_EtaleCohomology_DivisorCycles_MatUnitsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.MatrixUnitConstruction
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {A : Subalgebra C (Mat C N)} {p : Fin n → Mat C N}

theorem LateralTheory.DivDb.MatrixUnitConstruction.sand_right (hp : Sys p) {i j : Fin n} {x : Mat C N} (h : p i * x * p j = x) : x * p j = x := by sorry
