-- Prove2me | Theorems.hex_51.hex_b7.Thm_SharpIntermediateSubgroupBounds_normalizedOddGaussianRight_le
-- name    : SharpIntermediateSubgroupBounds.normalizedOddGaussianRight_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T05:47:55.186494+00:00
-- url     : https://prove2.me/theorems/51b7df1b-b808-4ea3-9319-3fe5ee4dd5b0
-- title:
--   Sharp Intermediate Subgroup Bounds: normalized Odd Gaussian Right le
-- statement:
--   The Sharp Intermediate Subgroup Bounds construction uses the normalized Odd Gaussian Right le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sebastienpalcoux/sharp-intermediate-subgroup-bounds/blob/522d6dfcb5d25d47455375e3df0f8a561b7b780b/SharpIntermediateSubgroupBounds/Gaussian.lean#L693-L728
-- source:
--   https://github.com/sebastienpalcoux/sharp-intermediate-subgroup-bounds/blob/522d6dfcb5d25d47455375e3df0f8a561b7b780b/SharpIntermediateSubgroupBounds/Gaussian.lean#L693-L728

import Definitions.hex_1d.hex_fe.Def_SharpIntermediateSubgroupBounds_QBinomial
import Definitions.hex_c8.hex_79.Def_SharpIntermediateSubgroupBounds_Theta
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Group.Tannery
import Definitions.hex_ae.hex_9a.Def_SharpIntermediateSubgroupBounds_Gaussian
set_option autoImplicit true
open SharpIntermediateSubgroupBounds
open scoped BigOperators Topology
open Filter Finset Real

theorem SharpIntermediateSubgroupBounds.normalizedOddGaussianRight_le {p a j : ℕ} (hp : 2 ≤ p) :
    normalizedOddGaussianRight p a j ≤
      eulerC (p : ℝ) ^ 2 * (p : ℝ)⁻¹ ^ (j * (j + 1)) := by sorry
