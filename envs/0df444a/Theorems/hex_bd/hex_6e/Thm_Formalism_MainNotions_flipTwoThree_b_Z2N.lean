-- Prove2me | Theorems.hex_bd.hex_6e.Thm_Formalism_MainNotions_flipTwoThree_b_Z2N
-- name    : Formalism.MainNotions.flipTwoThree.b_Z2N
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:05:05.367007+00:00
-- url     : https://prove2.me/theorems/bd6ed50a-4dc5-51e8-ae59-484d4fd0f864
-- title:
--   flip Two Three: b Z2 N
-- statement:
--   The flip Two Three construction uses the b Z2 N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L688-L709
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L688-L709

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset

theorem Formalism.MainNotions.flipTwoThree.b_Z2N : ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, ∀ (ι σ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ] [Nonempty σ]
    (TT T2 : Finset ι) (N' N m : ℕ) (hN' : 0 < N') (nu : ι → Fin N' → ℕ) (A w : ι → ℕ)
    (a b' L logT logg logOm : ℝ) (logOms : ι → σ → ℝ) (logTh logK : σ → ℝ),
    Disjoint TT T2 → N' ≤ N → 1 ≤ L → Real.log a ≤ L → 1 ≤ b' → b' ≤ a → (N : ℝ) * L ≤ b' →
    0 ≤ logT → 0 ≤ logg → (m : ℝ) ^ 2 * (N : ℝ) ^ 2 * (L + logT + logg) ≤ N * b' * L →
    (∀ τ, Antitone (nu τ)) →
    (∀ τ ∈ TT, a ≤ A τ ∧ (A τ : ℝ) ≤ 2 * a ∧ nu τ ⟨0, hN'⟩ = A τ + w τ ∧ (w τ : ℝ) ≤ 2 * b' ∧
      ∀ i, i ≠ ⟨0, hN'⟩ → (nu τ i : ℝ) ≤ (2 + C₀) * b') →
    (∀ τ, τ ∉ TT → τ ∉ T2 → ∀ i, (nu τ i : ℝ) ≤ (2 + C₀) * b') →
    (∀ τ, Formalism.HermitianLattices.TraceIntegrality.mean (logOms τ) = logOm) → |logOm| ≤ C₀ * L →
    Formalism.HermitianLattices.TraceIntegrality.mean logTh ≤ C₀ * Fintype.card ι * (N : ℝ) ^ 2 * L →
    (∀ s, logK s ≤ ∑ τ, Formalism.HermitianLattices.TraceIntegrality.placeTerm (nu τ) (logOms τ s) + logTh s
        + C₀ * Fintype.card ι * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 * (L + logT + logg)) →
    Formalism.HermitianLattices.TraceIntegrality.mean logK ≤ ∑ τ ∈ TT, Formalism.HermitianLattices.TraceIntegrality.topTerm (A τ) logOm +
              ∑ τ ∈ T2, Formalism.HermitianLattices.TraceIntegrality.placeTerm (nu τ) logOm + C * Fintype.card ι * N * b' * L := by sorry
