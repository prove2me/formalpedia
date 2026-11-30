-- Prove2me | Theorems.hex_8d.hex_67.Thm_GlobalTheory_ZetaProd_prod_three_tail
-- name    : GlobalTheory.ZetaProd.prod_three_tail
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:43:11.601796+00:00
-- url     : https://prove2.me/theorems/8d67e6a5-6d5d-42bf-b6f2-0663c231d120
-- title:
--   Zeta Prod: prod three tail
-- statement:
--   The Zeta Prod construction uses the prod three tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ZetaProdSphereVolumeBounds.lean#L116-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ZetaProdSphereVolumeBounds.lean#L116-L130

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

theorem GlobalTheory.ZetaProd.prod_three_tail (n : ℕ) :
    ∏ l ∈ Finset.Icc 3 (n + 8), (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ l) ≤
      1.398 * (1 - 0.0047 * (1 / 2) ^ n) := by sorry
