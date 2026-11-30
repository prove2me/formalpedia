-- Prove2me | Theorems.hex_d7.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mem_forms_one_df2fd104d133
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mem_forms_one_df2fd104d133
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:18:57.040156+00:00
-- url     : https://prove2.me/theorems/d776a977-80f2-4958-be3f-04ef0e98d162
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog mem forms one df2fd104d133: P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog mem forms one df2fd104d133
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog mem forms one df2fd104d133 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog mem forms one df2fd104d133 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSpanStepHomog.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSpanStepHomog.lean#L69-L71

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mem_forms_one_df2fd104d133 {q : ℕ} (w : Fin q → Ω) (i : Fin q) : w i ∈ forms w 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SpanStepHomog».«mem_forms_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mem_forms_one_df2fd104d133
