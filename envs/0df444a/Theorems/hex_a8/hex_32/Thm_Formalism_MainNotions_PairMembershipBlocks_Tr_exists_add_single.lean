-- Prove2me | Theorems.hex_a8.hex_32.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_exists_add_single
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.exists_add_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T05:47:11.359245+00:00
-- url     : https://prove2.me/theorems/a8325c35-5351-5fa5-99c4-5e613b3765d4
-- title:
--   Tr: exists add single
-- statement:
--   The Tr construction uses the exists add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L25-L27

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

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.exists_add_single (i : σ) (s : σ →₀ ℕ) (h : s i ≠ 0) : ∃ s', s = s' + Finsupp.single i 1 := by sorry
