-- Prove2me | Theorems.hex_90.hex_df.Thm_PositivityTheory_ThKF0_Grow_Impl_word
-- name    : PositivityTheory.ThKF0.Grow.Impl.word
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:56:10.892718+00:00
-- url     : https://prove2.me/theorems/90dfb9df-9e7f-51b7-b306-9645e5c1d51d
-- title:
--   Impl: word
-- statement:
--   The Impl construction uses the word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowInt.lean#L253-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowInt.lean#L253-L266

import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_15.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowInt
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
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}

theorem PositivityTheory.ThKF0.Grow.Impl.word (hψ : IsStd ψ) {μ : @Measure (κ → AF F) (borel _)} (hμ : IsHaar μ) {T : Module.End ℂ ((κ → AF F) → ℂ)}
    {s : Pt F κ →ₗ[AF F] Pt F κ} (hT : Impl ψ T s) {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (hs : Bd s d c) {Φ : (κ → AF F) → ℂ}
    (hΦ : Φ ∈ schA F κ) (R : ℝ) (l : List (V F κ × V F κ)) (hl : ∀ w ∈ l, ‖w‖ ≤ R) :
    ∃ l' : List (V F κ × V F κ), l'.length = l.length ∧ (∀ w ∈ l', ‖w‖ ≤ c * R) ∧ T (word ψ l' Φ) = word ψ l (T Φ) := by sorry
