-- Prove2me | Theorems.hex_50.hex_52.Thm_GroundTheory_FunctionField_Divisor_exists_indexOfSpeciality_pos
-- name    : GroundTheory.FunctionField.Divisor.exists_indexOfSpeciality_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:39.820428+00:00
-- url     : https://prove2.me/theorems/50521a96-bf14-5e84-bfcb-13b7ab0ded05
-- title:
--   Divisor: exists index Of Speciality pos
-- statement:
--   The Divisor construction uses the exists index Of Speciality pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/WeilDifferential.lean#L120-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/WeilDifferential.lean#L120-L134

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
import Definitions.hex_fa.hex_5c.Def_GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
import Definitions.hex_c8.hex_01.Def_GroundTheory_FunctionField_WeilDifferential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.FunctionField
open Module Repartition
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open GroundTheory.FunctionField.Divisor

theorem GroundTheory.FunctionField.Divisor.exists_indexOfSpeciality_pos : ∃ D : Divisor k K, 0 < indexOfSpeciality D := by sorry
