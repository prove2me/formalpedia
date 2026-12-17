-- Prove2me | Theorems.hex_8e.hex_c6.Thm_GlobalTheory_Vert_Model_trdeg_functionField_eq_relDim
-- name    : GlobalTheory.Vert.Model.trdeg_functionField_eq_relDim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:54:36.832674+00:00
-- url     : https://prove2.me/theorems/8ec6a105-78dc-54fc-87f2-1fa09a8231ef
-- title:
--   Model: trdeg function Field eq rel Dim
-- statement:
--   The Model construction uses the trdeg function Field eq rel Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelFunctionFieldTrdegEqRelDim.lean#L36-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelFunctionFieldTrdegEqRelDim.lean#L36-L53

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

theorem GlobalTheory.Vert.Model.trdeg_functionField_eq_relDim {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (Z : Model O) :
    letI := (Spec.preimage (Z.X.fromSpecStalk (genericPoint Z.X) ≫ Z.str)).hom.toAlgebra
    Algebra.trdeg O Z.X.functionField = Z.relDim := by sorry
