-- Prove2me | Theorems.hex_cc.hex_e3.Thm_UpperTheory_Ru_crystallineComparison_splitRules
-- name    : UpperTheory.Ru.crystallineComparison.splitRules
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:46.67974+00:00
-- url     : https://prove2.me/theorems/cce376f0-c219-5900-9508-50a7cdac8fb8
-- title:
--   crystalline Comparison: split Rules
-- statement:
--   The crystalline Comparison construction uses the split Rules property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/SplitsOfSplitOn.lean#L152-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/SplitsOfSplitOn.lean#L152-L178

import Definitions.hex_15.hex_88.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitRules
import Definitions.hex_bb.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitsOfSplitOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Ru.crystallineComparison.splitRules : SplitRules := by sorry
