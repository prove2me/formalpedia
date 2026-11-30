-- Prove2me | Theorems.hex_af.hex_3d.Thm_GlobalTheory_zetaProd_sphereVolume_bounds
-- name    : GlobalTheory.zetaProd_sphereVolume_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:03:45.090806+00:00
-- url     : https://prove2.me/theorems/af3d89f6-a84f-4f91-be0e-293cc9c2c9d7
-- title:
--   Global Theory: zeta Prod sphere Volume bounds
-- statement:
--   The Global Theory construction uses the zeta Prod sphere Volume bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ZetaProdSphereVolumeBounds.lean#L186-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ZetaProdSphereVolumeBounds.lean#L186-L191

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

theorem GlobalTheory.zetaProd_sphereVolume_bounds :
    (∀ N : ℕ, ∏ l ∈ Finset.Icc 2 N, (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ l) < 2.3) ∧
    (∀ N : ℕ, ∏ l ∈ Finset.Icc 3 N, (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ l) < 1.4) ∧
    ∀ l : ℕ, 1 ≤ l → 2 * Real.pi ^ l / ((l - 1).factorial : ℝ) ≤ 32.5 := by sorry
