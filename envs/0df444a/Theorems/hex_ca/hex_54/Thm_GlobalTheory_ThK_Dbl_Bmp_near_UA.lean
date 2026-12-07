-- Prove2me | Theorems.hex_ca.hex_54.Thm_GlobalTheory_ThK_Dbl_Bmp_near_UA
-- name    : GlobalTheory.ThK.Dbl.Bmp.near_UA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:29:14.456575+00:00
-- url     : https://prove2.me/theorems/ca54aa9d-aae0-5d44-8416-5ea50f48c708
-- title:
--   Bmp: near UA
-- statement:
--   The Bmp construction uses the near UA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/NearUnits.lean#L30-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/NearUnits.lean#L30-L70

import Definitions.hex_93.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_MemLam
import Definitions.hex_8c.hex_48.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadStmt
import Definitions.hex_b6.hex_ab.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocMeas
import Definitions.hex_f6.hex_94.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_PfDict
import Definitions.hex_95.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactOpenAddSubgroup
import Definitions.hex_70.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NearUnits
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.SplitFlip PositivityTheory.KCo PositivityTheory.ThK.SplitDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.ThK.Dbl.Bmp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {n d : ℕ}

theorem GlobalTheory.ThK.Dbl.Bmp.near_UA (h : PositivityTheory.KCo.IsSec σ t sec) {X : Spc F E n} (hu : IsUnit ((incM F X.J).map (piW t))) {U : Set (UA σ X.J)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ p in 𝓝 ((1, 1) : Matrix (Fin n) (Fin n) (Fv F v) × Matrix (Fin n) (Fin n) (Fv F v)), ∀ g ∈ UAt σ X (evFin F v),
      (mat g).map (piW t) = p.1 → (mat g⁻¹).map (piW t) = p.2 → g ∈ U := by sorry
