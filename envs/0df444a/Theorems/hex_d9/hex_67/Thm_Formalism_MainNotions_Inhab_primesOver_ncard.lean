-- Prove2me | Theorems.hex_d9.hex_67.Thm_Formalism_MainNotions_Inhab_primesOver_ncard
-- name    : Formalism.MainNotions.Inhab.primesOver_ncard
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:47:43.839568+00:00
-- url     : https://prove2.me/theorems/d967c3a6-3298-5451-8130-41bade5ee667
-- title:
--   Inhab: primes Over ncard
-- statement:
--   The Inhab construction uses the primes Over ncard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldMemLevelOfCoprime.lean#L60-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldMemLevelOfCoprime.lean#L60-L87

import Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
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
variable {R : Ranks} (H : Host R)

theorem Formalism.MainNotions.Inhab.primesOver_ncard (E : Type) [Field E] [NumberField E] (p : ℕ) (hp : p.Prime) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 E)).ncard = (placesOver E p).ncard := by sorry
