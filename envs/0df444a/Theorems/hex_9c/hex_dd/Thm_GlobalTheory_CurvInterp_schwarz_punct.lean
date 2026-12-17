-- Prove2me | Theorems.hex_9c.hex_dd.Thm_GlobalTheory_CurvInterp_schwarz_punct
-- name    : GlobalTheory.CurvInterp.schwarz_punct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:42:46.87149+00:00
-- url     : https://prove2.me/theorems/9cddb9d0-7323-5bcf-b3d2-3b9619f7547d
-- title:
--   Curv Interp: schwarz punct
-- statement:
--   The Curv Interp construction uses the schwarz punct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareMetricBoundPuncturedPolydisc.lean#L98-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareMetricBoundPuncturedPolydisc.lean#L98-L282

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricPuncturedPolydiscBounds
import Definitions.hex_49.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricBoundPuncturedPolydisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Complex Metric Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp
open GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram GlobalTheory.PoincareBounds

theorem GlobalTheory.CurvInterp.schwarz_punct : ∀ (e m n k : ℕ) (hk : k ≤ n) (σ : Fin m → Option (Fin e)) (ρ : ℝ)
    (φ : (Fin e → ℂ) → Fin n → ℂ), 0 < ρ → DifferentiableOn ℂ φ (Metric.ball 0 ρ) →
    (∀ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, φ z ∈ GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.polydisc n 1) →
    (∀ z ∈ punct σ ρ, φ z ∈ GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.punctured hk 1) →
    ∃ ρ' C : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ ∀ z ∈ punct σ ρ', ∀ w,
      GlobalTheory.HermFrame.gnorm (GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram.poincareGram k (φ z)) (fderiv ℂ φ z w) ≤
        C * GlobalTheory.HermFrame.gnorm (modelGram σ z) w := by sorry
