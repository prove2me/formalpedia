-- Prove2me | Theorems.hex_56.hex_d7.Thm_Formalism_MainNotions_PairMembershipBlocks_coeff_sumSupp
-- name    : Formalism.MainNotions.PairMembershipBlocks.coeff_sumSupp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T04:52:36.92401+00:00
-- url     : https://prove2.me/theorems/56d72336-3c5c-5353-8174-38dddab4b3a3
-- title:
--   Pair Membership Blocks: coeff sum Supp
-- statement:
--   The Pair Membership Blocks construction uses the coeff sum Supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffOneTTens.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffOneTTens.lean#L13-L21

import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
import Definitions.hex_d2.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_SymGSupport
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.PairMembershipBlocks.coeff_sumSupp {σ R S : Type*} [CommSemiring R] [CommSemiring S] (F : MvPolynomial σ R) (g : R → S)
    (hg : g 0 = 0) (mo : σ →₀ ℕ) : (∑ x ∈ F.support, monomial x (g (F.coeff x))).coeff mo = g (F.coeff mo) := by sorry
