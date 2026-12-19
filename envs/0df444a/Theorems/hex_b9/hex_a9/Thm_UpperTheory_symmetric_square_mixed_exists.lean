-- Prove2me | Theorems.hex_b9.hex_a9.Thm_UpperTheory_symmetric_square_mixed_exists
-- name    : UpperTheory.symmetric_square_mixed_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T15:02:02.546496+00:00
-- url     : https://prove2.me/theorems/b9a94946-4254-5e6a-a71a-04e737f9c1d6
-- title:
--   Upper Theory: symmetric square mixed exists
-- statement:
--   The Upper Theory construction uses the symmetric square mixed exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SymmetricSquareMixedExists.lean#L88-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SymmetricSquareMixedExists.lean#L88-L127

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_4f.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IndTwo
import Definitions.hex_21.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IndSymp
import Definitions.hex_22.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SymmetricSquareMixedExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Sd.S2 Matrix

theorem UpperTheory.symmetric_square_mixed_exists :
    UpperTheory.V.Sd.S2.MixEx := by sorry
