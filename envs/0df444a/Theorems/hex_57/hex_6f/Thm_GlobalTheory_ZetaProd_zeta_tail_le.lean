-- Prove2me | Theorems.hex_57.hex_6f.Thm_GlobalTheory_ZetaProd_zeta_tail_le
-- name    : GlobalTheory.ZetaProd.zeta_tail_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:38:02.324399+00:00
-- url     : https://prove2.me/theorems/576f64db-e633-4d2b-bdda-93f5b5ece644
-- title:
--   Zeta Prod: zeta tail le
-- statement:
--   The Zeta Prod construction uses the zeta tail le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ZetaProdSphereVolumeBounds.lean#L81-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ZetaProdSphereVolumeBounds.lean#L81-L93

import Mathlib
import Definitions.hex_b0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZetaProdSphereVolumeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Real
open GlobalTheory
open GlobalTheory.ZetaProd

theorem GlobalTheory.ZetaProd.zeta_tail_le (n : ℕ) :
    (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (n + 9)) ≤ 1 + 0.00235 * (1 / 2) ^ n := by sorry
