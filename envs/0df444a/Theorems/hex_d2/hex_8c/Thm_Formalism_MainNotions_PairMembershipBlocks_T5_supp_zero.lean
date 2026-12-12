-- Prove2me | Theorems.hex_d2.hex_8c.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_supp_zero
-- name    : Formalism.MainNotions.PairMembershipBlocks.T5.supp_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:17:25.752582+00:00
-- url     : https://prove2.me/theorems/d28ce74b-142a-5547-bcaf-0e8c958fdd2f
-- title:
--   T5: supp zero
-- statement:
--   The T5 construction uses the supp zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/RenameMemSupported.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/RenameMemSupported.lean#L28-L31

import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight
import Definitions.hex_2e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembVB
import Definitions.hex_52.hex_d0.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FrameZeroLe
import Definitions.hex_04.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RenameMemSupported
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
open Formalism.MainNotions.PairMembershipBlocks.T5

theorem Formalism.MainNotions.PairMembershipBlocks.T5.supp_zero {τ R : Type*} [CommSemiring R] {s : Set τ} {P : MvPolynomial τ R} (hP : P ∈ supported R s)
    {d : τ →₀ ℕ} (hd : d ∈ P.support) {v : τ} (hv : v ∉ s) : d v = 0 := by sorry
