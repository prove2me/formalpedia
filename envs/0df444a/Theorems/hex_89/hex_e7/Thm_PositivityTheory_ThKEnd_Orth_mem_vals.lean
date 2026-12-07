-- Prove2me | Theorems.hex_89.hex_e7.Thm_PositivityTheory_ThKEnd_Orth_mem_vals
-- name    : PositivityTheory.ThKEnd.Orth.mem_vals
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:09:30.099297+00:00
-- url     : https://prove2.me/theorems/89e78654-554a-5640-a22e-6c8f3b5ecce4
-- title:
--   Orth: mem vals
-- statement:
--   The Orth construction uses the mem vals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/LocDecompOf.lean#L88-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/LocDecompOf.lean#L88-L127

import Definitions.hex_5a.hex_77.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_PairLocOf
import Definitions.hex_61.hex_6e.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_Imports
import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_3d.hex_02.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_LocDecompOf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst GlobalTheory.SplitFlip PositivityTheory.KCo
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}

theorem PositivityTheory.ThKEnd.Orth.mem_vals (hB : ThetaBasic) (hE : EpsOf) (hU : PositivityTheory.ThKF.Unimod) (hp : IsPair B M χX χW om r s r' s') {v : Pl F}
    {P : Type} [AddCommGroup P] [Module ℂ P] {p : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] P} (onto : (SB _).map p = ⊤)
    (ker : ∀ φ ∈ SB _, p φ = 0 → φ ∈ augAt om v) {ρ : UAt σ W (evFin F v) → Module.End ℂ P}
    (hρ : ∀ h, ∀ φ ∈ SB _, ∃ φ₁ ∈ SB _, Acts (evFin F v) (om (1, h.1)) φ φ₁ ∧ ρ h (p φ) = p φ₁)
    (S : Set (Fn F n d)) (hc : ∀ Φ ∈ Submodule.span ℂ S, Φ ∈ schA F _ ∧ M.Conv om Φ)
    (hS : ∀ Φ ∈ S, ∃ f φ, (∀ u, φ u ∈ SB _) ∧ (∀ᶠ u in cofinite, φ u = M.vac u) ∧ Φ = pure f φ ∧
      ∀ ψ ∈ SB _, pure f (Function.update φ v ψ) ∈ S) :
    ∀ Φ ∈ Submodule.span ℂ S, M.I om Φ ∈ Submodule.span ℂ (vals ρ fun h => rt h.1) := by sorry
