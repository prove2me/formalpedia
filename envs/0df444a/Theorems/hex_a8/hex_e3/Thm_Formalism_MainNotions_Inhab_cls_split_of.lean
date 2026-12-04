-- Prove2me | Theorems.hex_a8.hex_e3.Thm_Formalism_MainNotions_Inhab_cls_split_of
-- name    : Formalism.MainNotions.Inhab.cls_split_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:51:40.876362+00:00
-- url     : https://prove2.me/theorems/a8e3c091-b62d-5c10-8ff9-a35b2146e155
-- title:
--   Inhab: cls split of
-- statement:
--   The Inhab construction uses the cls split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldMemLevelOfCoprime.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldMemLevelOfCoprime.lean#L56-L58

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
variable {R : Ranks} (H : Host R)

theorem Formalism.MainNotions.Inhab.cls_split_of {p : ℕ} (h2 : p ∉ H.small) (hq : p ≠ H.q) (hd : p ≠ H.d)
    (hj : jacobiSym (-(H.d : ℤ)) p = 1) : H.cls p = .splitK := by sorry
