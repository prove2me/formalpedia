-- Prove2me | Theorems.hex_ca.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_mem_locIn_self_aeb35833ee68
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_mem_locIn_self_aeb35833ee68
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:02.102147+00:00
-- url     : https://prove2.me/theorems/ca607617-8e75-4111-b504-0868df905f28
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs mem loc In self aeb35833ee68: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs mem loc
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs mem loc In self aeb35833ee68 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span Secs mem loc In self aeb35833ee68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SpanSecsMemLocInSelf.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SpanSecsMemLocInSelf.lean#L16-L18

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_mem_locIn_self_aeb35833ee68 {A : Subalgebra F Ω} {p : Ideal A} [hp : p.IsPrime] {a : Ω} (ha : a ∈ A) :
    a ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«spanSecs_mem_locIn_self» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_spanSecs_mem_locIn_self_aeb35833ee68
