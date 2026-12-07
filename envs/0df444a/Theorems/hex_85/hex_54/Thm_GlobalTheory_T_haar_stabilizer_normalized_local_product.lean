-- Prove2me | Theorems.hex_85.hex_54.Thm_GlobalTheory_T_haar_stabilizer_normalized_local_product
-- name    : GlobalTheory.T.haar_stabilizer_normalized_local_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:56:03.335797+00:00
-- url     : https://prove2.me/theorems/8554e6f5-f3e2-5015-bd94-38a50e20f4b8
-- title:
--   T: haar stabilizer normalized local product
-- statement:
--   The T construction uses the haar stabilizer normalized local product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarStabilizerNormalizedLocalProductStatement.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarStabilizerNormalizedLocalProductStatement.lean#L14-L34

import Mathlib
import Definitions.hex_a9.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerNormalizedLocalProduct
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_d1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerNormalizedLocalProductStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.haar_stabilizer_normalized_local_product : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), GlobalTheory.FunPr.Hypotheses₂ → ∀ (B : Base F E) (n : ℕ) (X : Spc F E n) (r s : ℕ), B.IsGood σ → X.IsHerm σ B r s →
    ∀ (K : Subgroup (UA σ X.J)), IsStab B K → ∀ (μK : Measure K) (μ : Measure (AE F E)ˣ), μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ (μKv : ∀ v : Pl F, Measure (KAt K (evFin F v))), (∀ v, IsNormK K (evFin F v) (μKv v)) →
    ∀ (μEv : ∀ v : Pl F, Measure (idelesAt E (evFin F v))), (∀ v, IsNormE E v (μEv v)) →
    ∀ (μKi : Measure (KAt K (evI F))), IsNormK K (evI F) μKi → ∀ (μEi : Measure (idelesAt E (evI F))), μEi.IsHaarMeasure →
    SigmaFinite μK ∧ SigmaFinite μ ∧ SigmaFinite (μKi.map Subtype.val) ∧ SigmaFinite (μEi.map Subtype.val) ∧
    (∀ v, SigmaFinite ((μKv v).map Subtype.val) ∧ SigmaFinite ((μEv v).map Subtype.val)) ∧
    (∀ v, Measurable fun p : K × (AE F E)ˣ => (compAt σ X.J v p.1.1, unitAt E v p.2)) ∧
    Measurable (fun p : K × (AE F E)ˣ => (compArch σ X.J p.1.1, unitArch F E p.2)) ∧
    (∀ v, MeasurableSet {q : UA σ X.J × (AE F E)ˣ | q.1 ∈ KAt K (evFin F v) ∧ q.2 ∈ unitsAt E v}) ∧
    (∀ v, ((μKv v).map Subtype.val).prod ((μEv v).map Subtype.val)
      {q : UA σ X.J × (AE F E)ˣ | q.1 ∈ KAt K (evFin F v) ∧ q.2 ∈ unitsAt E v} = 1) ∧
    (∀ p : K × (AE F E)ˣ, ∀ᶠ v in cofinite, compAt σ X.J v p.1.1 ∈ KAt K (evFin F v) ∧ unitAt E v p.2 ∈ unitsAt E v) ∧
    ∃ κ : ℝ≥0, κ ≠ 0 ∧ GlobalTheory.RestrMeas.IsCylProd (W := Unit) (V := Pl F)
      (fun _ (p : K × (AE F E)ˣ) => (compArch σ X.J p.1.1, unitArch F E p.2))
      (fun v p => (compAt σ X.J v p.1.1, unitAt E v p.2))
      (fun v => {q : UA σ X.J × (AE F E)ˣ | q.1 ∈ KAt K (evFin F v) ∧ q.2 ∈ unitsAt E v})
      (fun _ => (μKi.map Subtype.val).prod (μEi.map Subtype.val))
      (fun v => ((μKv v).map Subtype.val).prod ((μEv v).map Subtype.val))
      (κ • μK.prod μ) := by sorry
