-- Prove2me | Theorems.hex_4d.hex_5d.Thm_LevelTowerAlt_MuBd_Gr_of_contDiffAt
-- name    : LevelTowerAlt.MuBd.Gr.of_contDiffAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:04:01.9112+00:00
-- url     : https://prove2.me/theorems/4d5df28b-82d6-4d4e-b97c-d70fb8c6cdd2
-- title:
--   Gr: of cont Diff At
-- statement:
--   The Gr construction uses the of cont Diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SubmatrixGram.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SubmatrixGram.lean#L103-L107

import Mathlib
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Asymptotics
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements
open scoped ComplexOrder
open LevelTowerAlt LevelTowerAlt.MuBd
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {l : Filter V} {L E : V → ℝ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem LevelTowerAlt.MuBd.Gr.of_contDiffAt {t₀ : V} (hl : l ≤ 𝓝 t₀) (hL : (fun _ => (1 : ℝ)) =O[l] L) (hE : (fun _ => (1 : ℝ)) =O[l] E)
    {f : V → F} (hf : ContDiffAt ℝ 1 f t₀) : Gr l L E f := by sorry
