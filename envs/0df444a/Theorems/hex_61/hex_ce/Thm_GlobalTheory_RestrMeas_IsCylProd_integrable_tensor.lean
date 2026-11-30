-- Prove2me | Theorems.hex_61.hex_ce.Thm_GlobalTheory_RestrMeas_IsCylProd_integrable_tensor
-- name    : GlobalTheory.RestrMeas.IsCylProd.integrable_tensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:39:25.897113+00:00
-- url     : https://prove2.me/theorems/61ceb0e1-b3a9-505c-942a-3adc55f83fcd
-- title:
--   Is Cyl Prod: integrable tensor
-- statement:
--   The Is Cyl Prod construction uses the integrable tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralFintypeProdEqProd.lean#L197-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralFintypeProdEqProd.lean#L197-L218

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

theorem GlobalTheory.RestrMeas.IsCylProd.integrable_tensor (hX : ∀ x, ∀ᶠ v in cofinite, pf v x ∈ K v) {S₀ : Finset V}
    (hS : ∀ v ∉ S₀, μf v (K v) = 1) (h1 : ∀ v ∉ S₀, ∀ y ∈ K v, ff v y = 1)
    (hfa : ∀ w, Integrable (fa w) (μa w)) (hff : ∀ v, Integrable (ff v) (μf v)) {C : ℝ}
    (hC : ∀ S : Finset V, S₀ ⊆ S → ∏ v ∈ S, ∫ y, ‖ff v y‖ ∂μf v ≤ C) :
    Integrable (fun x => (∏ w, fa w (pa w x)) * ∏ᶠ v, ff v (pf v x)) μ := by sorry
