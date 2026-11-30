-- Prove2me | Theorems.hex_d7.hex_37.Thm_LateralTheory_DivDb_MatrixUnitConstruction_idemL
-- name    : LateralTheory.DivDb.MatrixUnitConstruction.idemL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:49:35.48234+00:00
-- url     : https://prove2.me/theorems/d737ac6e-0ae7-51c5-996e-e4207c3e89b3
-- title:
--   Matrix Unit Construction: idem L
-- statement:
--   The Matrix Unit Construction construction uses the idem L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MatUnitsOf.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MatUnitsOf.lean#L20-L21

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

theorem LateralTheory.DivDb.MatrixUnitConstruction.idemL (hp : Sys p) (i : Fin n) (X : Mat C N) : p i * (p i * X) = p i * X := by sorry
