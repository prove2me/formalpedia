-- Prove2me | Theorems.hex_b0.hex_35.Thm_GlobalTheory_QVec_model
-- name    : GlobalTheory.QVec.model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:40:45.221378+00:00
-- url     : https://prove2.me/theorems/b035c12f-3eaa-5001-ab5e-e85e9e30b10c
-- title:
--   QVec: model
-- statement:
--   The QVec construction uses the model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/QuadraticExtensionCharactersPlaces.lean#L34-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/QuadraticExtensionCharactersPlaces.lean#L34-L74

import Mathlib
import Definitions.hex_bd.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RescOne
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_92.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentSubMulComplementEqComplement
import Definitions.hex_ae.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixSupportedAtPlaceOfIsHalfSplitPoint
import Definitions.hex_e9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationTwoVariableModelAndLineExte
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_a6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationEqOnVacuaOfEqOneStatement
import Definitions.hex_72.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricTestFunctionIntegralAdelicReductionStatement
import Definitions.hex_1f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceFrameMovedBackIsLatticeBasisStatement
import Definitions.hex_85.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralFrameMatrixIffMemSplitHalfHomLatticeStatement
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ListConvolutionDistinctPlacesSupportedAndComposiStatement
import Definitions.hex_d5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseEqOfSameIdempotentPrimeStatement
import Definitions.hex_11.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuadraticExtensionCharactersPlaces
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_7e.hex_11.Thm_Formalism_FourierDecayAlt_P_A5x7_datum
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_cd.hex_08.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_model
import Theorems.hex_fa.hex_9e.Thm_Formalism_G0_AllButLESmithP_down
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_ab.hex_b3.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_down
import Theorems.hex_04.hex_ef.Thm_Formalism_L2_DIV_DivTied3_ofSplit
import Theorems.hex_ad.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_down
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.AdForm ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.QVec
open GlobalTheory.LocMod.StepVec
open Formalism.L2.DIV (kP resS)
variable {D : D7} {S T : HSp D}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

theorem GlobalTheory.QVec.model (q : GlobalTheory.FinPl.SplitPt D k) (FS : Frame k S.rank Y') (FT : Frame k T.rank Y)
    {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1))
    {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hS : Submodule.IsLattice D.host.E ΛS) (hT : Submodule.IsLattice D.host.E ΛT)
    (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D)) {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {e : AE D} (he : IsIdemSum e P)
    {w : Formalism.L2.DIV.Pl D.host.E} (hw : w ∈ P) (hq : Formalism.L2.NTheta.IsIdemAt q.e w) {π' : EAf D →+* k}
    (hint : ∀ z : EAf D, z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E ↔ (1 - toEAf D q.e) * z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E ∧ π' z ∈ 𝒪[k])
    (hres : ∀ w' : Formalism.L2.DIV.Pl D.host.E, w' ≠ w → ∀ (z : EAf D) (hz : z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E)
      (hz' : (1 - toEAf D q.e) * z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E),
      resS D.host.F w' ⟨(1 - toEAf D q.e) * z, hz'⟩ = resS D.host.F w' ⟨z, hz⟩)
    (W : (∀ w : Formalism.L2.DIV.Pl D.host.E, Matrix (Fin T.rank) (Fin S.rank) (kP w)) → ℂ)
    (hW : ∀ y y', (∀ w' ∈ P.erase w, y w' = y' w') → W y = W y')
    {f₀ : WO S T → ℂ} (hf₀ : IsThetaFunO ψ S T f₀) {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)}
    (hTm : IsPlaceModel ψ (symplO S T) (heisO ψ S T) e (latO S T ΛS ΛT fun _ => True) 1 f₀ Tm) :
    ∃ T₁, (ofSplit q).IsModel ψ FS FT T₁ ∧ ∀ om (Φ₀ : Matrix (Fin T.rank) (Fin S.rank) k → ℂ),
      (∀ z, Φ₀ z ≠ 0 → ∀ i j, z i j ∈ 𝒪[k]) →
      (∀ N, IsIntM N → om (fun w => redM w N) = Φ₀ (N.map π') * W fun w => redM w N) → ∀ Φ : SB (Matrix Y Y' k),
      (∀ x, Φ.1 ((ofSplit q).down FS FT x) = Φ₀ ((frMapO S T βS βT x).map π')) → Tm (datum e βS βT om) = T₁ Φ := by sorry
