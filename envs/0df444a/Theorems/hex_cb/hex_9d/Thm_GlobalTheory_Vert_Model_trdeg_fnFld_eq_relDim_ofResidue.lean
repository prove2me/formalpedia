-- Prove2me | Theorems.hex_cb.hex_9d.Thm_GlobalTheory_Vert_Model_trdeg_fnFld_eq_relDim_ofResidue
-- name    : GlobalTheory.Vert.Model.trdeg_fnFld_eq_relDim_ofResidue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:45.095871+00:00
-- url     : https://prove2.me/theorems/cb9d814f-18b6-5386-a0a2-6a3aeab8df99
-- title:
--   Model: trdeg fn Fld eq rel Dim of Residue
-- statement:
--   The Model construction uses the trdeg fn Fld eq rel Dim of Residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelFunctionFieldTrdegEqRelDim.lean#L71-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelFunctionFieldTrdegEqRelDim.lean#L71-L87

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

theorem GlobalTheory.Vert.Model.trdeg_fnFld_eq_relDim_ofResidue : ∀ (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (Z : GlobalTheory.Vert.Model O),
    letI := Z.fnConst.toAlgebra; Algebra.trdeg O Z.fnFld = Z.relDim := by sorry
