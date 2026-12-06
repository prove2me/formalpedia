-- Prove2me | Theorems.hex_87.hex_2d.Thm_GlobalTheory_IdeleArchBound_lintegral_subgroup_lt_top
-- name    : GlobalTheory.IdeleArchBound.lintegral_subgroup_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:46:40.164777+00:00
-- url     : https://prove2.me/theorems/872dc08b-be7d-5fa2-b63a-0b0556b81188
-- title:
--   Idele Arch Bound: lintegral subgroup lt top
-- statement:
--   The Idele Arch Bound construction uses the lintegral subgroup lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleStabilizerDecayIntegralFinite.lean#L60-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleStabilizerDecayIntegralFinite.lean#L60-L192

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_cc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayMeasurable
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerIsOpen
import Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal
import Definitions.hex_ef.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerDecayIntegralFinite
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleArchBound
open scoped ENNReal
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V]

theorem GlobalTheory.IdeleArchBound.lintegral_subgroup_lt_top {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [SFinite μ] (S : Subgroup G) (hS : MeasurableSet (S : Set G))
    (L : V →L[ℝ] V →L[ℝ] V) (p : G → V) (hpm : Measurable p)
    (hone : L (p 1) = ContinuousLinearMap.id ℝ V)
    (hL : ∀ g h, L (p (g * h)) = (L (p g)).comp (L (p h))) (hp : ∀ g h, p (g * h) = L (p g) (p h))
    (hsurj : ∀ x, (L x).det ≠ 0 → ∃ h ∈ S, p h = x)
    (hfin : ∀ R : ℝ, μ {g | g ∈ S ∧ ‖p g‖ ≤ R ∧ ‖p g⁻¹‖ ≤ R} < ⊤) (k : ℕ) :
    ∫⁻ g in S, ENNReal.ofReal (((1 + ‖p g‖) ^ (Module.finrank ℝ V * (k + 1) + 1))⁻¹ * |(L (p g)).det| ^ (k + 1)) ∂μ
      < ⊤ := by sorry
