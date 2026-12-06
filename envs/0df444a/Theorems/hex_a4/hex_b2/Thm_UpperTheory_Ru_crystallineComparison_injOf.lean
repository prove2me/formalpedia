-- Prove2me | Theorems.hex_a4.hex_b2.Thm_UpperTheory_Ru_crystallineComparison_injOf
-- name    : UpperTheory.Ru.crystallineComparison.injOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:26:03.626674+00:00
-- url     : https://prove2.me/theorems/a4b26198-492d-50ba-bd80-eab702e0b473
-- title:
--   crystalline Comparison: inj Of
-- statement:
--   The crystalline Comparison construction uses the inj Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/EqZeroOfCoord.lean#L29-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/EqZeroOfCoord.lean#L29-L47

import Definitions.hex_30.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VInduction
import Definitions.hex_e7.hex_53.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_EqZeroOfCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct

theorem UpperTheory.Ru.crystallineComparison.injOf :
    UpperTheory.Ru.crystallineComparison.InjOf := by sorry
