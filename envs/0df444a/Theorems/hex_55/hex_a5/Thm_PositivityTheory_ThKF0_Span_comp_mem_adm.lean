-- Prove2me | Theorems.hex_55.hex_a5.Thm_PositivityTheory_ThKF0_Span_comp_mem_adm
-- name    : PositivityTheory.ThKF0.Span.comp_mem_adm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:57:10.725356+00:00
-- url     : https://prove2.me/theorems/55a55bfa-177e-5518-88fc-909b5b475ac6
-- title:
--   Span: comp mem adm
-- statement:
--   The Span construction uses the comp mem adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MCSpan.lean#L116-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MCSpan.lean#L116-L147

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_fc.hex_60.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_ExistsScaledIntegralLatticeSubset
import Mathlib
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorCosetScaledIntegralEqRestrictedProduct
import Definitions.hex_20.hex_21.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MCSpan
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.EvAdm
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Span
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKF0.Span.comp_mem_adm {κ₁ : Type} [Fintype κ₁] (e : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ₁ → AF F) → ℂ)) (ei : SInf F κ →L[ℂ] SInf F κ₁)
    (ev : ∀ v : Pl F, ((κ → Fv F v) → ℂ) →ₗ[ℂ] ((κ₁ → Fv F v) → ℂ))
    (hSB : ∀ v, ∀ φ ∈ SB (κ → Fv F v), ev v φ ∈ SB (κ₁ → Fv F v))
    (hstd : ∀ᶠ v in cofinite, ev v (Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1) =
      Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1)
    (hloc : ∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1) →
      e (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (ei f) fun v => ev v (φ v)) :
    ∀ l ∈ (adeleClass F).adm κ₁, l ∘ₗ e ∈ (adeleClass F).adm κ := by sorry
