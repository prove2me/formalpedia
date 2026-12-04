-- Prove2me | Theorems.hex_c2.hex_c1.Thm_UpperTheory_ExcSet_mem_ramSet_of_dvd
-- name    : UpperTheory.ExcSet.mem_ramSet_of_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:19:02.803417+00:00
-- url     : https://prove2.me/theorems/c2c17d0f-b5c5-5854-b23c-540792bc0d63
-- title:
--   Exc Set: mem ram Set of dvd
-- statement:
--   The Exc Set construction uses the mem ram Set of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExcSet.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExcSet.lean#L10-L18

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

theorem UpperTheory.ExcSet.mem_ramSet_of_dvd (D : D7) {l : ℕ} (hl : l.Prime) (h : l ∣ D.host.condN) : l ∈ Formalism.MainNotions.JumpSetsAlt.ramSet D := by sorry
