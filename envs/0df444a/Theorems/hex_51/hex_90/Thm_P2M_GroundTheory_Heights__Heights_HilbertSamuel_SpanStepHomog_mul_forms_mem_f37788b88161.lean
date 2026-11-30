-- Prove2me | Theorems.hex_51.hex_90.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mul_forms_mem_f37788b88161
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mul_forms_mem_f37788b88161
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:17:41.429458+00:00
-- url     : https://prove2.me/theorems/5190a31f-fd54-5e65-8f1a-24aa614ded19
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog mul forms mem f37788b88161: P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog mul forms mem f37788b88161
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog mul forms mem f37788b88161 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog mul forms mem f37788b88161 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSpanStepHomog.lean#L40-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSpanStepHomog.lean#L40-L63

import Mathlib
import Definitions.hex_e9.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSpanStepHomog
import Definitions.hex_76.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSpanStepLocal
import Definitions.hex_41.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSpanStepHomog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SpanStepHomog
variable {K : Type} [Fintype K] {ι : K → Type} {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mul_forms_mem_f37788b88161 {q r : ℕ} {w : Fin q → Ω} {d : Fin r → ℕ} {t : Fin r → Ω} {N e : ℕ} {x f : Ω}
    (hx : x ∈ gradedSpan w d t N) (hf : f ∈ forms w e) : x * f ∈ gradedSpan w d t (N + e) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SpanStepHomog».«mul_forms_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mul_forms_mem_f37788b88161
