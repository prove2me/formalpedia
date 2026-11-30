-- Prove2me | Theorems.hex_75.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_exists_mul_pow_mem_forms_95b90bac5bf5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_exists_mul_pow_mem_forms_95b90bac5bf5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:27.572687+00:00
-- url     : https://prove2.me/theorems/753aef36-0ea6-5fb1-9a7e-94962ec6b50e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog exists mul pow mem forms 95b90bac5bf5: P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog exists mul pow mem forms 95
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog exists mul pow mem forms 95b90bac5bf5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog exists mul pow mem forms 95b90bac5bf5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSpanStepHomog.lean#L78-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSpanStepHomog.lean#L78-L104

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_exists_mul_pow_mem_forms_95b90bac5bf5 {q : ℕ} {w : Fin q → Ω} {j : Fin q} (hj : w j ≠ 0) {c : Ω}
    (hc : c ∈ Algebra.adjoin ℤ (Set.range fun i => w i / w j)) : ∃ E : ℕ, c * w j ^ E ∈ forms w E := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SpanStepHomog».«exists_mul_pow_mem_forms» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_exists_mul_pow_mem_forms_95b90bac5bf5
