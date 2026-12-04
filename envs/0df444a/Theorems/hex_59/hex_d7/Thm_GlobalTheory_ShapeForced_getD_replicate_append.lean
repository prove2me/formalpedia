-- Prove2me | Theorems.hex_59.hex_d7.Thm_GlobalTheory_ShapeForced_getD_replicate_append
-- name    : GlobalTheory.ShapeForced.getD_replicate_append
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:49:43.534291+00:00
-- url     : https://prove2.me/theorems/59d70cfd-9070-5131-bbdd-f1247d7bded9
-- title:
--   Shape Forced: get D replicate append
-- statement:
--   The Shape Forced construction uses the get D replicate append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointShapeForcedLambda.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointShapeForcedLambda.lean#L9-L18

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_0a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeForcedLambda
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.ShapeForced
open Formalism.BasicNotions.TH

theorem GlobalTheory.ShapeForced.getD_replicate_append (m k : ℕ) (u w : ℚ) (i : ℕ) :
    (List.replicate m u ++ List.replicate k w).getD i 0 = if i < m then u else if i < m + k then w else 0 := by sorry
