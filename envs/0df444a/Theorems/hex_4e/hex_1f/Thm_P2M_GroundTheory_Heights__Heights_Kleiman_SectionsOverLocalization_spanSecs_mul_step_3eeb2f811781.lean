-- Prove2me | Theorems.hex_4e.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_mul_step_3eeb2f811781
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_mul_step_3eeb2f811781
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:00:31.372967+00:00
-- url     : https://prove2.me/theorems/4e1fe9b8-ec28-52c8-86b2-4c588a4a1c15
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs mul step 3eeb2f811781: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs mul step 3eeb2f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs mul step 3eeb2f811781 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs mul step 3eeb2f811781 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SpanSecsMemLocInSelf.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SpanSecsMemLocInSelf.lean#L20-L31

import Mathlib
import Definitions.hex_7d.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTail
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_0c.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SpanSecsMemLocInSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_mul_step_3eeb2f811781 {B : Subalgebra F Ω} {q : Ideal B} [hq : q.IsPrime] {T : Set Ω} {u g : Ω}
    (hg : g ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn B q) (hu : ∃ b : B, b ∉ q ∧ (b : Ω) * u ∈ Submodule.span B T) :
    ∃ b : B, b ∉ q ∧ (b : Ω) * (g * u) ∈ Submodule.span B T := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«spanSecs_mul_step» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_mul_step_3eeb2f811781
