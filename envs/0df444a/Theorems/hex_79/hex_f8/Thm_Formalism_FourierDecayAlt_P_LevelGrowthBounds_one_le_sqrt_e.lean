-- Prove2me | Theorems.hex_79.hex_f8.Thm_Formalism_FourierDecayAlt_P_LevelGrowthBounds_one_le_sqrt_e
-- name    : Formalism.FourierDecayAlt.P.LevelGrowthBounds.one_le_sqrt_e
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:04:58.673812+00:00
-- url     : https://prove2.me/theorems/79f8f3d0-cb93-4293-a67e-ce5f30e8a9a7
-- title:
--   Level Growth Bounds: one le sqrt e
-- statement:
--   The Level Growth Bounds construction uses the one le sqrt e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelGrowthBounds.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelGrowthBounds.lean#L40-L42

import Definitions.hex_2f.hex_45.Def_Formalism_HermitianCurvature_LevelRecursionCondNeeded
import Mathlib
import Definitions.hex_5c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelGrowthBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelGrowthBounds
open Finset Real

theorem Formalism.FourierDecayAlt.P.LevelGrowthBounds.one_le_sqrt_e {e : ℕ → ℝ} (he : ∀ i, 0 ≤ e i) (l : ℕ) : (1:ℝ) ≤ √(1 + e l) := by sorry
