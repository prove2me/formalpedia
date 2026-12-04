-- Prove2me | Theorems.hex_b7.hex_cc.Thm_UpperTheory_ExcSet_ramSet_subset_excSet
-- name    : UpperTheory.ExcSet.ramSet_subset_excSet
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:24.437423+00:00
-- url     : https://prove2.me/theorems/b7cc9c03-9a15-5480-8123-5272b5179f2f
-- title:
--   Exc Set: ram Set subset exc Set
-- statement:
--   The Exc Set construction uses the ram Set subset exc Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExcSet.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExcSet.lean#L20-L24

import Mathlib
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_f8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExponentLogLeOfCut
import Definitions.hex_06.hex_17.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExcSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
open UpperTheory UpperTheory.ExcSet

theorem UpperTheory.ExcSet.ramSet_subset_excSet (D : D7) : Formalism.MainNotions.JumpSetsAlt.ramSet D ⊆ Formalism.MainNotions.JumpSetsAlt.excSet D := by sorry
