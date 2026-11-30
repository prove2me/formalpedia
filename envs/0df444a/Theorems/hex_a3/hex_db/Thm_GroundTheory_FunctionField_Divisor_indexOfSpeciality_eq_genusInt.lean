-- Prove2me | Theorems.hex_a3.hex_db.Thm_GroundTheory_FunctionField_Divisor_indexOfSpeciality_eq_genusInt
-- name    : GroundTheory.FunctionField.Divisor.indexOfSpeciality_eq_genusInt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:22:36.991133+00:00
-- url     : https://prove2.me/theorems/a3db57c2-cb00-55c0-a8f4-585af21e5ed7
-- title:
--   Divisor: index Of Speciality eq genus Int
-- statement:
--   The Divisor construction uses the index Of Speciality eq genus Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ExistsBoundDegSubFinrankL.lean#L221-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ExistsBoundDegSubFinrankL.lean#L221-L229

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
import Definitions.hex_fa.hex_5c.Def_GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module Repartition
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open Divisor
open GroundTheory.FunctionField.Divisor

theorem GroundTheory.FunctionField.Divisor.indexOfSpeciality_eq_genusInt (D : Divisor k K) :
    (indexOfSpeciality D : ℤ) = finrank k (L D) - deg D - 1 + genusInt k K := by sorry
