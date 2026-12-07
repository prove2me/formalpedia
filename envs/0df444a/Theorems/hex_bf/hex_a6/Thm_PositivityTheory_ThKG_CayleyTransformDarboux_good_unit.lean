-- Prove2me | Theorems.hex_bf.hex_a6.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_good_unit
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.good_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:09.506463+00:00
-- url     : https://prove2.me/theorems/bfa66329-0fff-5ed4-954c-648df1eef4f0
-- title:
--   Cayley Transform Darboux: good unit
-- statement:
--   The Cayley Transform Darboux construction uses the good unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/DarbouxExt.lean#L159-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/DarbouxExt.lean#L159-L181

import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
import Definitions.hex_54.hex_31.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus
import Definitions.hex_b2.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EqZeroOfTheta
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_14.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOne
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_b6.hex_47.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_DarbouxExt
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Matrix
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKG.CayleyTransformDarboux.good_unit (hc : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) {n : ℕ} (a : AE F E) (a2 : a + a = 1)
    (g : Matrix (Fin n) (Fin n) (AE F E)) (hg : ∀ i j, (g - 1) i j ∈ atI F E) (h0 : ∀ w, (g.map (piInf (τ w)) + 1).det ≠ 0) :
    ∃ t : GL (Fin n) (AE F E), t.1 = a • (g + 1) ∧ ((GeneralLinearGroup.det t : (AE F E)ˣ) : AE F E) - 1 ∈ atI F E := by sorry
