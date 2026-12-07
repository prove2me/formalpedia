-- Prove2me | Theorems.hex_86.hex_af.Thm_PositivityTheory_ThKF0_Grow_word_bound
-- name    : PositivityTheory.ThKF0.Grow.word_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:41:13.666096+00:00
-- url     : https://prove2.me/theorems/86afebb0-9a5f-5e9d-992b-8b7878a93921
-- title:
--   Grow: word bound
-- statement:
--   The Grow construction uses the word bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowInt.lean#L212-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowInt.lean#L212-L251

import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_15.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}

theorem PositivityTheory.ThKF0.Grow.word_bound (hψ : IsStd ψ) {μ : @Measure (κ → AF F) (borel _)} (hμ : IsHaar μ) (n : ℕ) :
    ∀ Φ ∈ schA F κ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ l : List (V F κ × V F κ), l.length = n → ∀ c : ℝ≥0, (∀ w ∈ l, ‖w‖ ≤ c) →
      nsq μ (word ψ l Φ) ≤ C * (c : ℝ≥0∞) ^ (2 * n) := by sorry
