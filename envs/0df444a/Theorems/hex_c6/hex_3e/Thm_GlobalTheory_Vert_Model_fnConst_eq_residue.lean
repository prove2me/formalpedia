-- Prove2me | Theorems.hex_c6.hex_3e.Thm_GlobalTheory_Vert_Model_fnConst_eq_residue
-- name    : GlobalTheory.Vert.Model.fnConst_eq_residue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:16.332078+00:00
-- url     : https://prove2.me/theorems/c63ec9cc-9fe6-5b03-ba53-be14132e4a1c
-- title:
--   Model: fn Const eq residue
-- statement:
--   The Model construction uses the fn Const eq residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelFunctionFieldTrdegEqRelDim.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelFunctionFieldTrdegEqRelDim.lean#L55-L69

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_91.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldMapCompCongr
import Definitions.hex_25.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartTrdegEqRelDim
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_4e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelFunctionFieldTrdegEqRelDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model

theorem GlobalTheory.Vert.Model.fnConst_eq_residue {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (Z : Model O) (g : O) :
    Z.fnConst g = (Z.X.residue (genericPoint Z.X)).hom
      ((Spec.preimage (Z.X.fromSpecStalk (genericPoint Z.X) ≫ Z.str)).hom g) := by sorry
