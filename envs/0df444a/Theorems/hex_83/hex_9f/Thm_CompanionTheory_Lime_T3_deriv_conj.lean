-- Prove2me | Theorems.hex_83.hex_9f.Thm_CompanionTheory_Lime_T3_deriv_conj
-- name    : CompanionTheory.Lime.T3.deriv_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:16:04.317477+00:00
-- url     : https://prove2.me/theorems/839f4a73-f1ed-5fa6-8c00-2e71ed79361b
-- title:
--   T3: deriv conj
-- statement:
--   The T3 construction uses the deriv conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/LipschitzEstimate.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/LipschitzEstimate.lean#L47-L56

import Definitions.hex_2b.hex_20.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_DerivativeUpperBound
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open ReciprocityTheory.ChartRestriction.DS (smD smE actM)
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}
open scoped Matrix.Norms.Frobenius

theorem CompanionTheory.Lime.T3.deriv_conj (X : Matrix (Fin n) (Fin n) ℂ) (a b : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    HasDerivAt (fun t : ℝ => a * emb e (NormedSpace.exp ((t : ℂ) • X)) * b) (a * embL e X * b) 0 := by sorry
