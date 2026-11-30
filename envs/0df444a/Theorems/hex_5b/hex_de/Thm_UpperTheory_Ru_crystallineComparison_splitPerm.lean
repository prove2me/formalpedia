-- Prove2me | Theorems.hex_5b.hex_de.Thm_UpperTheory_Ru_crystallineComparison_splitPerm
-- name    : UpperTheory.Ru.crystallineComparison.splitPerm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:55:16.393627+00:00
-- url     : https://prove2.me/theorems/5bdefa55-23c9-5dfc-a860-ce435413c1b1
-- title:
--   crystalline Comparison: split Perm
-- statement:
--   The crystalline Comparison construction uses the split Perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/SplitOnSpec.lean#L178-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/SplitOnSpec.lean#L178-L277

import Definitions.hex_bb.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitsOfSplitOn
import Definitions.hex_22.hex_8c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitOnSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.crystallineComparison UpperTheory.Ru.crystallineComparison

theorem UpperTheory.Ru.crystallineComparison.splitPerm :
    UpperTheory.Ru.crystallineComparison.SplitPerm := by sorry
