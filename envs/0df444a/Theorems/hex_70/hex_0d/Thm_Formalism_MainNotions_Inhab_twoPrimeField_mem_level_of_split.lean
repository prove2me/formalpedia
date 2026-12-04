-- Prove2me | Theorems.hex_70.hex_0d.Thm_Formalism_MainNotions_Inhab_twoPrimeField_mem_level_of_split
-- name    : Formalism.MainNotions.Inhab.twoPrimeField_mem_level_of_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:46:44.241444+00:00
-- url     : https://prove2.me/theorems/700d369e-09cf-5375-b539-40112d0e82d2
-- title:
--   Inhab: two Prime Field mem level of split
-- statement:
--   The Inhab construction uses the two Prime Field mem level of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldMemLevelOfCoprime.lean#L259-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldMemLevelOfCoprime.lean#L259-L262

import Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)

theorem Formalism.MainNotions.Inhab.twoPrimeField_mem_level_of_split (u0 : R.A) (ex : Finset ℕ) {T : ℕ} (h : T ∈ ex) (hp : T.Prime)
    (hc : (host2 B u0 ex).cls T = .splitK) : T ∈ (host2 B u0 ex).levelPrimes := by sorry
