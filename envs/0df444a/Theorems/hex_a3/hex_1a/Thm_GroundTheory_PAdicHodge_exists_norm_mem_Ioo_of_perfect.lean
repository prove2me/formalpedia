-- Prove2me | Theorems.hex_a3.hex_1a.Thm_GroundTheory_PAdicHodge_exists_norm_mem_Ioo_of_perfect
-- name    : GroundTheory.PAdicHodge.exists_norm_mem_Ioo_of_perfect
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:49:53.373137+00:00
-- url     : https://prove2.me/theorems/a31a05f6-c58d-5696-ae08-2c40ea7c61d7
-- title:
--   PAdic Hodge: exists norm mem Ioo of perfect
-- statement:
--   The PAdic Hodge construction uses the exists norm mem Ioo of perfect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L306-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L306-L341

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace

theorem GroundTheory.PAdicHodge.exists_norm_mem_Ioo_of_perfect (p : ℕ) [hp : Fact p.Prime] {L : Type*}
    [NontriviallyNormedField L] [CharP L p] [PerfectRing L p] {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∃ c : L, α < ‖c‖ ∧ ‖c‖ < β := by sorry
