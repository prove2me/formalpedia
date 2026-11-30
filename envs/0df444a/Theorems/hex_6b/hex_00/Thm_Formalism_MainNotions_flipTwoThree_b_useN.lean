-- Prove2me | Theorems.hex_6b.hex_00.Thm_Formalism_MainNotions_flipTwoThree_b_useN
-- name    : Formalism.MainNotions.flipTwoThree.b_useN
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:05:36.870554+00:00
-- url     : https://prove2.me/theorems/6b000e42-2fbf-5a05-bd41-4fd8e50c5e99
-- title:
--   flip Two Three: b use N
-- statement:
--   The flip Two Three construction uses the b use N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L155-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L155-L188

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

theorem Formalism.MainNotions.flipTwoThree.b_useN : ∀ C₀ c : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (TT : Finset ι) (N : ℕ)
    (lam : ι → DomWeight N) (sg : ι → DomWeight (N - 1)) (A bt : ι → ℝ)
    (b' L logT eta S mt logP : ℝ), 0 < N →
    1 ≤ L → 0 ≤ logT → 0 ≤ b' → 0 ≤ eta → 0 ≤ S → 0 ≤ mt →
    (∀ ρ (i : Fin (N - 1)), (sg ρ).w i ≤ (lam ρ).w ⟨i.1, by omega⟩ ∧ (lam ρ).w ⟨i.1 + 1, by omega⟩ ≤ (sg ρ).w i) →
    (∀ ρ, Real.log ((lam ρ).spread : ℝ) ≤ C₀ * L) →
    (∀ ρ ∈ TT, bt ρ ≤ 2 * b') →
    (∀ ρ ∈ TT, (interlacingGapSum (lam ρ) (sg ρ) : ℝ) ≤ bt ρ + eta + S) →
    (∀ ρ, ρ ∉ TT → (interlacingGapSum (lam ρ) (sg ρ) : ℝ) ≤ eta + S) →
    (∀ ρ, ∃ X : Finset (Fin (N - 1)), X.card ≤ 3 ∧ ((∑ i ∈ Xᶜ, leng (lam ρ) i : ℤ) : ℝ) ≤ eta + S) →
    (∀ ρ ∈ TT, A ρ - bt ρ - C₀ * (S + eta + mt) ≤ ((∑ i, (lam ρ).w i - ∑ i, (sg ρ).w i : ℤ) : ℝ)) →
    (∀ ρ, ρ ∉ TT → -(S + eta) - C₀ * mt ≤ ((∑ i, (lam ρ).w i - ∑ i, (sg ρ).w i : ℤ) : ℝ)) →
    logP ≤ ∑ ρ, (-((∑ i, (lam ρ).w i - ∑ i, (sg ρ).w i : ℤ) : ℝ) * logT +
      c * N * Real.log ((lam ρ).spread : ℝ) * (∑ i, ((min (leng (lam ρ) i) (interlacingGapSum (lam ρ) (sg ρ)) : ℤ) : ℝ)) +
      Real.log (dimV (lam ρ).w)) →
    logP ≤ -(∑ ρ ∈ TT, A ρ) * logT + C * TT.card * b' * (logT + (N : ℝ) * L)
        + C * Fintype.card ι * (eta + 3 * S + mt) * (logT + (N : ℝ) * L)
        + C * Fintype.card ι * (N : ℝ) ^ 2 * L := by sorry
