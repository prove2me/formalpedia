-- Prove2me | Theorems.hex_cd.hex_16.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_pderiv_mon_zero
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.pderiv_mon_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:49:30.811879+00:00
-- url     : https://prove2.me/theorems/cd16d24a-1293-5183-88aa-60f812789424
-- title:
--   Tr: pderiv mon zero
-- statement:
--   The Tr construction uses the pderiv mon zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L22-L23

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

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.pderiv_mon_zero (i : σ) (s : σ →₀ ℕ) (q : R) (h : s i = 0) : pderiv i (monomial s q) = 0 := by sorry
