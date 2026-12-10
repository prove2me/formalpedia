-- Prove2me | Theorems.hex_d6.hex_7d.Thm_P2M_Formalism_MainNotions_PairMembershipBlocks_X_mul_monomial__cf28d6accc0c
-- name    : P2M_Formalism_MainNotions_PairMembershipBlocks_X_mul_monomial__cf28d6accc0c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:13:17.809321+00:00
-- url     : https://prove2.me/theorems/d67d3718-7f23-5a8b-8270-f90f7f66ff1b
-- title:
--   P2 M Formalism Main Notions Pair Membership Blocks X mul monomial  cf28d6accc0c: P2 M Formalism Main Notions Pair Membership Blocks X mul monomial  cf28d6accc0c
-- statement:
--   The P2 M Formalism Main Notions Pair Membership Blocks X mul monomial  cf28d6accc0c construction uses the P2 M Formalism Main Notions Pair Membership Blocks X mul monomial  cf28d6accc0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L29-L31

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial
import Theorems.hex_1f.hex_e6.Thm_P2M_Formalism_GM_FrozenVariableComponents_X_mul_monomial__a165fb611689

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
variable {σ τ Kf : Type} [Field Kf]

theorem P2M_Formalism_MainNotions_PairMembershipBlocks_X_mul_monomial__cf28d6accc0c {R : Type} [CommSemiring R] (v : σ) (u : σ →₀ ℕ) (a : R) :
    (X v : MvPolynomial σ R) * monomial u a = monomial (Finsupp.single v 1 + u) a := by sorry

alias «Formalism».«MainNotions».«PairMembershipBlocks».«X_mul_monomial'» := P2M_Formalism_MainNotions_PairMembershipBlocks_X_mul_monomial__cf28d6accc0c
