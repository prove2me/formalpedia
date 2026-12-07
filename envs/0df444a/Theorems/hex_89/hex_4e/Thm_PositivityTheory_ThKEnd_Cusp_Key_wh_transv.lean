-- Prove2me | Theorems.hex_89.hex_4e.Thm_PositivityTheory_ThKEnd_Cusp_Key_wh_transv
-- name    : PositivityTheory.ThKEnd.Cusp.Key.wh_transv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:30:32.255592+00:00
-- url     : https://prove2.me/theorems/894e92b4-2b4b-5f8c-a197-62e9fbc8cfc9
-- title:
--   Key: wh transv
-- statement:
--   The Key construction uses the wh transv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ActsOfReads.lean#L339-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ActsOfReads.lean#L339-L373

import Definitions.hex_e0.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ExistsCond
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_5f.hex_f0.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ActsOfReads
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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

theorem PositivityTheory.ThKEnd.Cusp.Key.wh_transv (hσ : ∀ x, σ (σ x) = x) (uu : uᵀ * W.J * u.map σ = 0) (hΛ : IsWh (σ := σ) W u χ Λ) {g : UA σ W.J}
    (hg : g ∈ UAt σ W (evFin F v)) {i i' : Fin j} (hi : (i' : ℕ) = i + 1) {w : Fin d → Fv F v}
    (e : (cp t g).1 = 1 + Matrix.vecMulVec (fun a => t (u a i)) w) (hw : ∀ b ≤ i, (w ⬝ᵥ fun a => t (u a b)) = 0)
    {f} (hf : IsAut (W := W) f) : Λ (fun x => f (x * g)) = χ (sA v sec (w ⬝ᵥ fun a => t (u a i'))) * Λ f := by sorry
