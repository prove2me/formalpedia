-- Prove2me | Theorems.hex_7c.hex_9d.Thm_Formalism_MainNotions_NormalSetCounting_lowest_weight_congr
-- name    : Formalism.MainNotions.NormalSetCounting.lowest_weight_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:12:31.351468+00:00
-- url     : https://prove2.me/theorems/7c9dcdaa-8bd6-5f6f-96df-2f5ecd750411
-- title:
--   Normal Set Counting: lowest weight congr
-- statement:
--   The Normal Set Counting construction uses the lowest weight congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/LowestWeightNonposOffSet.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/LowestWeightNonposOffSet.lean#L30-L33

import Definitions.hex_6b.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_TlNonempty
import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ}

theorem Formalism.MainNotions.NormalSetCounting.lowest_weight_congr [NeZero n] (LL LL' : Letters ι) (S S' : Set ι) (F : MvPolynomial (ι × Fin n) R)
    (h : ∀ v ∈ F.vars, (v.1 ∈ S ↔ v.1 ∈ S') ∧ LL.vec v.1 = LL'.vec v.1) :
    lam1S LL S F = lam1S LL' S' F := by sorry
