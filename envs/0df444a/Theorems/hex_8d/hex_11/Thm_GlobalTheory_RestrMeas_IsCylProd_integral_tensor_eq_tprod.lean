-- Prove2me | Theorems.hex_8d.hex_11.Thm_GlobalTheory_RestrMeas_IsCylProd_integral_tensor_eq_tprod
-- name    : GlobalTheory.RestrMeas.IsCylProd.integral_tensor_eq_tprod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:39:28.671115+00:00
-- url     : https://prove2.me/theorems/8d11c157-508c-5542-8fed-89d3fc565f5e
-- title:
--   Is Cyl Prod: integral tensor eq tprod
-- statement:
--   The Is Cyl Prod construction uses the integral tensor eq tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralFintypeProdEqProd.lean#L268-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralFintypeProdEqProd.lean#L268-L275

import Mathlib
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.RestrMeas
variable {X W V : Type} {Ya : W → Type} {Yf : V → Type} {pa : ∀ w, X → Ya w} {pf : ∀ v, X → Yf v}
  {K : ∀ v, Set (Yf v)}
variable [MeasurableSpace X] [∀ w, MeasurableSpace (Ya w)] [∀ v, MeasurableSpace (Yf v)] [Countable V]
variable [Fintype W] {μa : ∀ w, Measure (Ya w)} {μf : ∀ v, Measure (Yf v)} {μ : Measure X}
  [∀ w, SigmaFinite (μa w)] [∀ v, SigmaFinite (μf v)]
variable (h : IsCylProd pa pf K μa μf μ) (ha : ∀ w, Measurable (pa w)) (hf : ∀ v, Measurable (pf v))
  (hK : ∀ v, MeasurableSet (K v))
include h ha hf hK
variable {𝕜 : Type} [RCLike 𝕜] {fa : ∀ w, Ya w → 𝕜} {ff : ∀ v, Yf v → 𝕜}

theorem GlobalTheory.RestrMeas.IsCylProd.integral_tensor_eq_tprod (hX : ∀ x, ∀ᶠ v in cofinite, pf v x ∈ K v) {S₀ : Finset V}
    (hS : ∀ v ∉ S₀, μf v (K v) = 1) (h1 : ∀ v ∉ S₀, ∀ y ∈ K v, ff v y = 1)
    (hfa : ∀ w, Integrable (fa w) (μa w)) (hff : ∀ v, Integrable (ff v) (μf v)) {C : ℝ}
    (hC : ∀ S : Finset V, S₀ ⊆ S → ∏ v ∈ S, ∫ y, ‖ff v y‖ ∂μf v ≤ C) :
    ∫ x, (∏ w, fa w (pa w x)) * ∏ᶠ v, ff v (pf v x) ∂μ = (∏ w, ∫ y, fa w y ∂μa w) * ∏' v, ∫ y, ff v y ∂μf v := by sorry
