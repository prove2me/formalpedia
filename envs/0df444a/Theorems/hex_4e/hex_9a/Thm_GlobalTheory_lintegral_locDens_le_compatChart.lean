-- Prove2me | Theorems.hex_4e.hex_9a.Thm_GlobalTheory_lintegral_locDens_le_compatChart
-- name    : GlobalTheory.lintegral_locDens_le_compatChart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:36:08.387024+00:00
-- url     : https://prove2.me/theorems/4e9ad74b-ad43-4c84-9f5f-296e2ca9968b
-- title:
--   Global Theory: lintegral loc Dens le compat Chart
-- statement:
--   The Global Theory construction uses the lintegral loc Dens le compat Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereLocalIntegral.lean#L10-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereLocalIntegral.lean#L10-L80

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_9f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereLocalIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.lintegral_locDens_le_compatChart {e : ℕ} {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (P : LocPot X) (O : Set X)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (j : Fin A.n) (r : ℝ) (hO : IsOpen O)
    (hP : IsPotentialOn A O P) (hψ : IsCompatChart A ψ)
    (hball : Metric.ball (0 : Fin e → ℂ) r ⊆ ψ.target)
    (hsrc : ∀ z ∈ Metric.ball (0 : Fin e → ℂ) r, ψ.symm z ∈ (A.chart j).source) :
    ∫⁻ y in (A.chart j).target ∩
        (A.chart j).symm ⁻¹' (ψ.symm '' Metric.ball (0 : Fin e → ℂ) r ∩ O),
        ENNReal.ofReal (locDens A (fun _ => P) j y) ≤
      ∫⁻ z in Metric.ball (0 : Fin e → ℂ) r ∩ ψ.symm ⁻¹' O,
        ENNReal.ofReal (maDens (fun _ => P.φ (ψ.symm z) ∘ ψ.symm) z) := by sorry
