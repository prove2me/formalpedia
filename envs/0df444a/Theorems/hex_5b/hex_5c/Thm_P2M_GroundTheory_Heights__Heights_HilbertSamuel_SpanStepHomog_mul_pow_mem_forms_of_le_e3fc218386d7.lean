-- Prove2me | Theorems.hex_5b.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mul_pow_mem_forms_of_le_e3fc218386d7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mul_pow_mem_forms_of_le_e3fc218386d7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:58.791461+00:00
-- url     : https://prove2.me/theorems/5b5c7f7c-3b22-52b7-b9cd-54b77b570e7e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog mul pow mem forms of le e3fc218386d7: P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog mul pow mem forms of le e3fc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog mul pow mem forms of le e3fc218386d7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog mul pow mem forms of le e3fc218386d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSpanStepHomog.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSpanStepHomog.lean#L106-L109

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mul_pow_mem_forms_of_le_e3fc218386d7 {q : ℕ} {w : Fin q → Ω} {j : Fin q} {c : Ω} {E E' : ℕ}
    (h : c * w j ^ E ∈ forms w E) (hle : E ≤ E') : c * w j ^ E' ∈ forms w E' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SpanStepHomog».«mul_pow_mem_forms_of_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mul_pow_mem_forms_of_le_e3fc218386d7
