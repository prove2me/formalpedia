-- Prove2me | Theorems.hex_9d.hex_e7.Thm_GlobalTheory_IntComb_dotForm_nondegenerate
-- name    : GlobalTheory.IntComb.dotForm_nondegenerate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:19:17.067216+00:00
-- url     : https://prove2.me/theorems/9de7bdd4-a7f3-59fd-bca8-f9221faba2d1
-- title:
--   Int Comb: dot Form nondegenerate
-- statement:
--   The Int Comb construction uses the dot Form nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicTemperedDistPoisson.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicTemperedDistPoisson.lean#L16-L25

import Mathlib
import Definitions.hex_f5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantDistributionCharacters
import Definitions.hex_01.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicTemperedDistPoisson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.IntComb

theorem GlobalTheory.IntComb.dotForm_nondegenerate (n : ℕ) : (dotForm n).Nondegenerate := by sorry
