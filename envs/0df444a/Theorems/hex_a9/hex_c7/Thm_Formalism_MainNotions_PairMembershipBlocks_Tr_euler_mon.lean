-- Prove2me | Theorems.hex_a9.hex_c7.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_euler_mon
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.euler_mon
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:09:49.300476+00:00
-- url     : https://prove2.me/theorems/a9c78dbe-3144-5b68-93e5-a42951fc53f9
-- title:
--   Tr: euler mon
-- statement:
--   The Tr construction uses the euler mon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L29-L33

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Tr
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {σ R : Type*} [CommSemiring R]

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.euler_mon (i : σ) (s : σ →₀ ℕ) (q : R) : X i * pderiv i (monomial s q) = monomial s (s i • q) := by sorry
