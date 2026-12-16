-- Prove2me | Theorems.hex_5c.hex_da.Thm_P2M_Formalism_MainNotions_NormalSetCounting_tl_surj__dd468f96bdba
-- name    : P2M_Formalism_MainNotions_NormalSetCounting_tl_surj__dd468f96bdba
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:56:44.584618+00:00
-- url     : https://prove2.me/theorems/5cdaafea-ff8c-543f-b52c-fa8e005d34ae
-- title:
--   P2 M Formalism Main Notions Normal Set Counting tl surj  dd468f96bdba: P2 M Formalism Main Notions Normal Set Counting tl surj  dd468f96bdba
-- statement:
--   The P2 M Formalism Main Notions Normal Set Counting tl surj  dd468f96bdba construction uses the P2 M Formalism Main Notions Normal Set Counting tl surj  dd468f96bdba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/LowestWeightNonposOffSet.lean#L163-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/LowestWeightNonposOffSet.lean#L163-L171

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
variable {n' r : ℕ} [NeZero n'] [NeZero r] {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}

theorem P2M_Formalism_MainNotions_NormalSetCounting_tl_surj__dd468f96bdba (hV : Fr.Valid L₁ N₁) (hJ : J = Fr.J) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (i : ℕ)
    (hi : i < Fr.J) (x : ℤ) (hx : x ∈ Fr.letters i) (hW : ¬ Fr.IsW i x) :
    ∃ t : TL J nL r, segZ t.1 = (i : ℤ) ∧ posTL Fr t = x := by sorry

alias «Formalism».«MainNotions».«NormalSetCounting».«tl_surj'» := P2M_Formalism_MainNotions_NormalSetCounting_tl_surj__dd468f96bdba
