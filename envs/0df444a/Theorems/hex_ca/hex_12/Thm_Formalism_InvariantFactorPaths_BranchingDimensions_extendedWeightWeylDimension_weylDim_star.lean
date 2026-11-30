-- Prove2me | Theorems.hex_ca.hex_12.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_extendedWeightWeylDimension_weylDim_star
-- name    : Formalism.InvariantFactorPaths.BranchingDimensions.extendedWeightWeylDimension.weylDim_star
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:13:12.775874+00:00
-- url     : https://prove2.me/theorems/ca129a6b-aaa7-433b-9b24-eac892d30e69
-- title:
--   extended Weight Weyl Dimension: weyl Dim star
-- statement:
--   The extended Weight Weyl Dimension construction uses the weyl Dim star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/ResidueClassEstimates/VandermondeRankEstimates/TTotal.lean#L90-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/ResidueClassEstimates/VandermondeRankEstimates/TTotal.lean#L90-L124

import Definitions.hex_2f.hex_c2.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_StatementT
import Definitions.hex_af.hex_12.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_VandermondeRankEstimates_TTotal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.BranchingDimensions
open Letters
open Formalism.InvariantFactorPaths.BranchingDimensions.extendedWeightWeylDimension

theorem Formalism.InvariantFactorPaths.BranchingDimensions.extendedWeightWeylDimension.weylDim_star {n : ℕ} (a : Fin n → ℤ) : weylDim n (extW (star a)) = weylDim n (extW a) := by sorry
