-- Prove2me | Theorems.hex_a6.hex_e5.Thm_Formalism_L2_DIV_EmbeddingLemmas_mem_pow_iff
-- name    : Formalism.L2.DIV.EmbeddingLemmas.mem_pow_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:55:23.394764+00:00
-- url     : https://prove2.me/theorems/a6e5cbe7-7294-5761-94e9-2a9142d513d0
-- title:
--   Embedding Lemmas: mem pow iff
-- statement:
--   The Embedding Lemmas construction uses the mem pow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/NormEqOneOfNotMem.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/NormEqOneOfNotMem.lean#L67-L75

import Definitions.hex_82.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_EmbExists
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_c6.hex_fe.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormEqOneOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.DworkPowerSeriesWeights
open Formalism.L2.DIV.EmbeddingLemmas
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.L2.DIV.EmbeddingLemmas.mem_pow_iff (w : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (hx : x ≠ 0) (m : ℕ) :
    x ∈ w.asIdeal ^ m ↔ (m : ℤ) ≤ vw w (x : K) := by sorry
