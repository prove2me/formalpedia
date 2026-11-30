-- Prove2me | Theorems.hex_91.hex_b6.Thm_UpperTheory_Ru_crystallineComparison_frEx
-- name    : UpperTheory.Ru.crystallineComparison.frEx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:33:46.122022+00:00
-- url     : https://prove2.me/theorems/91b67c10-20e2-5e33-a698-d1f8ff35f07f
-- title:
--   crystalline Comparison: fr Ex
-- statement:
--   The crystalline Comparison construction uses the fr Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/NatCastQb.lean#L132-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/NatCastQb.lean#L132-L138

import Definitions.hex_cf.hex_a6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TestFacts
import Definitions.hex_d7.hex_d7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NatCastQb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison
open UpperTheory.Ru.crystallineComparison

theorem UpperTheory.Ru.crystallineComparison.frEx :
    UpperTheory.Ru.crystallineComparison.FrEx := by sorry
