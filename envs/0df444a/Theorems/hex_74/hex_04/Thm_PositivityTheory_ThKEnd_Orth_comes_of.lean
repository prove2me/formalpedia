-- Prove2me | Theorems.hex_74.hex_04.Thm_PositivityTheory_ThKEnd_Orth_comes_of
-- name    : PositivityTheory.ThKEnd.Orth.comes_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:09:07.204901+00:00
-- url     : https://prove2.me/theorems/74045012-f4a9-5666-affd-4cfa9f9414e1
-- title:
--   Orth: comes of
-- statement:
--   The Orth construction uses the comes of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/LocDecompOf.lean#L129-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/LocDecompOf.lean#L129-L139

import Definitions.hex_5a.hex_77.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_PairLocOf
import Definitions.hex_61.hex_6e.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_Imports
import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_3d.hex_02.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_LocDecompOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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

theorem PositivityTheory.ThKEnd.Orth.comes_of {v : Pl F} {P : Type} [AddCommGroup P] [Module ℂ P] {p : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] P}
    (onto : (SB _).map p = ⊤) {ρ : UAt σ W (evFin F v) → Module.End ℂ P}
    (hρ : ∀ h, ∀ φ ∈ SB _, ∃ φ₁ ∈ SB _, Acts (evFin F v) (om (1, h.1)) φ φ₁ ∧ ρ h (p φ) = p φ₁) {f}
    (hf : ∃ (m : ℕ) (U : Fin m → P →ₗ[ℂ] (UA σ W.J → ℂ)) (ξ : Fin m → P),
      (∀ i, (∀ h x, U i (ρ h x) = rt h.1 (U i x)) ∧ ∀ x, U i x ∈ rapid σ W) ∧ f = ∑ i, U i (ξ i)) : Comes om v f := by sorry
