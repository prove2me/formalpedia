-- Prove2me | Theorems.hex_d3.hex_d5.Thm_PositivityTheory_ThKF0_Chr_fr_of_frame
-- name    : PositivityTheory.ThKF0.Chr.fr_of_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:31:48.149401+00:00
-- url     : https://prove2.me/theorems/d3d5ae1d-f200-59f1-9c7f-dfa2de11b8a7
-- title:
--   Chr: fr of frame
-- statement:
--   The Chr construction uses the fr of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/FrOfFrame.lean#L19-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/FrOfFrame.lean#L19-L74

import Definitions.hex_7f.hex_c1.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DoublingGramFromBlocks
import Definitions.hex_60.hex_93.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_AdelicCoordinatesEvalZeroFormMemAdmissible
import Definitions.hex_0e.hex_41.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_SchrodingerApplyZeroOfFst
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
import Definitions.hex_a5.hex_90.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneC
import Definitions.hex_20.hex_21.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MCSpan
import Definitions.hex_e7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitive
import Definitions.hex_fe.hex_4b.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_FrOfFrame
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
open PositivityTheory.Mix.Adapt Matrix

theorem PositivityTheory.ThKF0.Chr.fr_of_frame {R : Type} [CommRing R] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E} {β β₁ : Type} [Fintype β]
    [DecidableEq β] [Fintype β₁] [DecidableEq β₁] {J : Matrix β β E} {J₁ : Matrix β₁ β₁ E} {η : ℤˣ} (P : Matrix β (β₁ ⊕ Fin 2) E)
    (Q : Matrix (β₁ ⊕ Fin 2) β E) (h1 : P * Q = 1) (h2 : Q * P = 1)
    (hg : Pᵀ * J * P.map c = fromBlocks J₁ 0 0 !![0, 1; ((η : ℤ) : E), 0]) :
    Fr c J J₁ (hyp Unit η) (P.submatrix id .inl)
      (fromCols (replicateCol Unit fun i => P i (.inr 0)) (replicateCol Unit fun i => P i (.inr 1))) (Q.submatrix .inl id)
      (Q.submatrix (Sum.elim (fun _ => .inr 0) fun _ => .inr 1) id) := by sorry
