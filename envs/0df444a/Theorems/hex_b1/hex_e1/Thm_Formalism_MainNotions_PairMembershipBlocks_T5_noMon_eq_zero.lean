-- Prove2me | Theorems.hex_b1.hex_e1.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_noMon_eq_zero
-- name    : Formalism.MainNotions.PairMembershipBlocks.T5.noMon_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T06:34:11.198642+00:00
-- url     : https://prove2.me/theorems/b1e1a7a3-e6af-59ab-98e0-44d6c0bb8b61
-- title:
--   T5: no Mon eq zero
-- statement:
--   The T5 construction uses the no Mon eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TensZeroRight.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TensZeroRight.lean#L122-L126

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.T5
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.PairMembershipBlocks
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)

theorem Formalism.MainNotions.PairMembershipBlocks.T5.noMon_eq_zero (mo : TV n' (m + 1) →₀ ℕ) (h : ∀ x b, mo (noVar Fr hk nL x b) < lowP Fr p x) :
    noMon Fr p hk nL mo = 0 := by sorry
