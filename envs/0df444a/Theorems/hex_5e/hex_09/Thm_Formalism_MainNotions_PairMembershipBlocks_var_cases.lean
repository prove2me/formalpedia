-- Prove2me | Theorems.hex_5e.hex_09.Thm_Formalism_MainNotions_PairMembershipBlocks_var_cases
-- name    : Formalism.MainNotions.PairMembershipBlocks.var_cases
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T06:10:31.053387+00:00
-- url     : https://prove2.me/theorems/5e09c5e8-4b7a-5616-ae19-db3e09bdbdf0
-- title:
--   Pair Membership Blocks: var cases
-- statement:
--   The Pair Membership Blocks construction uses the var cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/RestOneOpOf.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/RestOneOpOf.lean#L15-L29

import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial
import Definitions.hex_d7.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestOneOpOf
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
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (hk : m + 1 = r + K) {J : ℕ} (nL : ZMod J → ℕ)

theorem Formalism.MainNotions.PairMembershipBlocks.var_cases (x0 : TL J nL r) (b : Fin (m + 1)) :
    (∃ a : Fin r, (posOf n' (posTL Fr x0), b) = plVar Fr hk nL x0 a) ∨
      ∃ c : Fin K, (posOf n' (posTL Fr x0), b) = noVar Fr hk nL x0 c := by sorry
