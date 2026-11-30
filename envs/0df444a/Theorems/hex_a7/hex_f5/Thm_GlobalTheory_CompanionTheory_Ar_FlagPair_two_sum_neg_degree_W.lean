-- Prove2me | Theorems.hex_a7.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_FlagPair_two_sum_neg_degree_W
-- name    : GlobalTheory.CompanionTheory.Ar.FlagPair.two_sum_neg_degree_W
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:54:18.844322+00:00
-- url     : https://prove2.me/theorems/a7f5a270-fa3a-5903-ad6d-438690a122e6
-- title:
--   Flag Pair: two sum neg degree W
-- statement:
--   The Flag Pair construction uses the two sum neg degree W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/OrthogonalFlagDegreeComparison.lean#L32-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/OrthogonalFlagDegreeComparison.lean#L32-L53

import Mathlib
import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_4d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeOrthogonalSumStatement
import Definitions.hex_c7.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeFullRankSublatticeStatement
import Definitions.hex_a4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OrthogonalFlagDegreeComparison
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPair

theorem GlobalTheory.CompanionTheory.Ar.FlagPair.two_sum_neg_degree_W : ∀ (K : Type) [Field K] [NumberField K] (E : HermitianBundle.{0} K)
    (Ψ : Type) [Fintype Ψ] (j k : ℕ) (A : FlagPair E Ψ j k), A.IsOrthFull →
    -E.normDegree ⊤ - ∑ τ, A.flatDeg τ ≤ 2 * ∑ τ, -E.normDegree (A.W τ).top ∧
      ∀ d : ℤ, d ≠ 0 → (∀ x : E.carrier, d • x ∈ ⨆ a, A.part a) →
        2 * ∑ τ, -E.normDegree (A.W τ).top ≤
          -E.normDegree ⊤ - ∑ τ, A.flatDeg τ +
            Module.finrank (𝓞 K) E.carrier * Real.log |(d : ℝ)| := by sorry
