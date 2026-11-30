-- Prove2me | Theorems.hex_6e.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_exists_mul_mem_4e54b5282494
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_exists_mul_mem_4e54b5282494
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:35:00.230953+00:00
-- url     : https://prove2.me/theorems/6ed8de27-b5c4-5ee7-91e8-eeb3a04757d8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs exists mul mem 4e54b5282494: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs exists mu
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs exists mul mem 4e54b5282494 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs exists mul mem 4e54b5282494 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SpanSecsMemLocInSelf.lean#L33-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SpanSecsMemLocInSelf.lean#L33-L50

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_exists_mul_mem_4e54b5282494 (B C : Subalgebra F Ω) (q : Ideal B) [hq : q.IsPrime]
    (hC : ∀ a ∈ C, a ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn B q) (T : Set Ω) {u : Ω} (hu : u ∈ Submodule.span C T) :
    ∃ b : B, b ∉ q ∧ (b : Ω) * u ∈ Submodule.span B T := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«spanSecs_exists_mul_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_exists_mul_mem_4e54b5282494
