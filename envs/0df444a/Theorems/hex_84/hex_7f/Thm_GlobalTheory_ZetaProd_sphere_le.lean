-- Prove2me | Theorems.hex_84.hex_7f.Thm_GlobalTheory_ZetaProd_sphere_le
-- name    : GlobalTheory.ZetaProd.sphere_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:43:34.301894+00:00
-- url     : https://prove2.me/theorems/847f4a4d-4020-445e-ba6e-706ba45894bd
-- title:
--   Zeta Prod: sphere le
-- statement:
--   The Zeta Prod construction uses the sphere le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ZetaProdSphereVolumeBounds.lean#L155-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ZetaProdSphereVolumeBounds.lean#L155-L182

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

theorem GlobalTheory.ZetaProd.sphere_le (l : ℕ) (hl : 1 ≤ l) :
    2 * Real.pi ^ l / ((l - 1).factorial : ℝ) ≤ 32.5 := by sorry
