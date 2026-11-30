-- Prove2me | Theorems.hex_b7.hex_38.Thm_GroundTheory_FunctionField_genus_eq_genusInt
-- name    : GroundTheory.FunctionField.genus_eq_genusInt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:21:54.727164+00:00
-- url     : https://prove2.me/theorems/b7383d81-b5a7-52b5-be77-2ecf2eca09c2
-- title:
--   Function Field: genus eq genus Int
-- statement:
--   The Function Field construction uses the genus eq genus Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ExistsBoundDegSubFinrankL.lean#L155-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ExistsBoundDegSubFinrankL.lean#L155-L156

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

theorem GroundTheory.FunctionField.genus_eq_genusInt (hk : algebraicClosure k K = ⊥) : (genus k K : ℤ) = genusInt k K := by sorry
