-- Prove2me | Theorems.hex_9a.hex_39.Thm_GlobalTheory_T_normalized_degree_le_rank_mul_slope
-- name    : GlobalTheory.T.normalized_degree_le_rank_mul_slope
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:11:33.253507+00:00
-- url     : https://prove2.me/theorems/9a398e05-d2a4-50ca-99ae-448cbf97a144
-- title:
--   T: normalized degree le rank mul slope
-- statement:
--   The T construction uses the normalized degree le rank mul slope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormalizedDegreeLeRankMulSlopeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormalizedDegreeLeRankMulSlopeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8d.hex_27.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeLeRankMulSlope
import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_74.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeLeRankMulSlopeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.normalized_degree_le_rank_mul_slope : ∀ (K : Type) [Field K] [NumberField K] (E : HermitianBundle.{0} K) (μ : ℝ), E.slopeMax ≤ (μ : EReal) → ∀ F : Submodule (𝓞 K) E.carrier, E.normDegree F ≤ E.rank F * μ := by sorry
