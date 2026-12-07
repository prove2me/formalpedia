-- Prove2me | Theorems.hex_99.hex_4e.Thm_PositivityTheory_ThKEnd_Cusp_Key_exists_l
-- name    : PositivityTheory.ThKEnd.Cusp.Key.exists_l
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:30:45.038314+00:00
-- url     : https://prove2.me/theorems/994e0d7d-ecbe-5b42-bc49-6ae5e6e8d23a
-- title:
--   Key: exists l
-- statement:
--   The Key construction uses the exists l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ActsOfReads.lean#L379-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ActsOfReads.lean#L379-L435

import Definitions.hex_e0.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ExistsCond
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_5f.hex_f0.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ActsOfReads
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.Key
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SplitFlip PositivityTheory.KCo
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d j : ℕ}
  {W : Spc F E d} {v : Pl F} {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E}
variable (h : IsSec σ t sec)
include h
variable (hd : W.J.det ≠ 0)
include hd
variable (hJ : ∀ a b, σ (W.J b a) = -W.J a b)
include hJ
variable {u : Matrix (Fin d) (Fin j) E} {χ : AddChar (AE F E) ℂ} {Λ : (UA σ W.J → ℂ) → ℂ}

theorem PositivityTheory.ThKEnd.Cusp.Key.exists_l (hσ : ∀ x, σ (σ x) = x) (uu : uᵀ * W.J * u.map σ = 0) (hΛ : IsWh (σ := σ) W u χ Λ) {ξ α S}
    (hS : IsLoc (n := n) (σ := σ) (W := W) t ξ α S) {e : Fin j → Fin d} {c : GL (Fin d) (Fv F v)} (hc : ∀ a i, c.1 a (e i) = t (u a i))
    (g : UA σ W.J) : ∃ l : (Matrix (Fin n) (Fin d) (Fv F v) → ℂ) →ₗ[ℂ] ℂ, LeftLaw ξ l ∧
      (∀ i i' : Fin j, (i' : ℕ) = i + 1 → ∀ T : Set (Fin d), (∀ b ≤ i, e b ∈ T) →
        ColLaw (χ.compAddMonoidHom (sA v sec)) T (e i) (e i') l) ∧
      ∀ k ∈ UAt σ W (evFin F v), ∀ φ ∈ SB _, Λ (fun x => S φ (x * (k * g))) =
        α (Matrix.GeneralLinearGroup.det (cp t k * cp t g)) * l fun Y => φ (Y * (c⁻¹ * (cp t k * cp t g)).1) := by sorry
