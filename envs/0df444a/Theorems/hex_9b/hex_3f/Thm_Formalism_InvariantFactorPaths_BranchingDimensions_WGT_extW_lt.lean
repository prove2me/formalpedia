-- Prove2me | Theorems.hex_9b.hex_3f.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_WGT_extW_lt
-- name    : Formalism.InvariantFactorPaths.BranchingDimensions.WGT.extW_lt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:34:17.794211+00:00
-- url     : https://prove2.me/theorems/9b3fdc6c-87de-413f-9edb-db3c5da7ab03
-- title:
--   WGT: ext W lt
-- statement:
--   The WGT construction uses the ext W lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/ResidueClassEstimates/VandermondeRankEstimates/WeylGT.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/ResidueClassEstimates/VandermondeRankEstimates/WeylGT.lean#L15-L16

import Definitions.hex_7b.hex_52.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_StatementW
import Definitions.hex_b9.hex_07.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_AntitoneOfMemGtBox
import Definitions.hex_ee.hex_95.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_VandermondeRankEstimates_WeylGT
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
open Formalism.InvariantFactorPaths.BranchingDimensions.WGT
open Formalism.InvariantFactorPaths.GelfandTsetlinBases (gtBox dGT stripsUp)

theorem Formalism.InvariantFactorPaths.BranchingDimensions.WGT.extW_lt {n : ℕ} (la : Fin n → ℤ) {m : ℕ} (h : m < n) : extW la m = la ⟨m, h⟩ := by sorry
