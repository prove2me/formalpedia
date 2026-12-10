-- Prove2me | Theorems.hex_bf.hex_97.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_sum_add_single
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.sum_add_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:47:11.934214+00:00
-- url     : https://prove2.me/theorems/bf975cea-2698-5784-a7ca-ef0768fbac63
-- title:
--   Tr: sum add single
-- statement:
--   The Tr construction uses the sum add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L266-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L266-L285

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
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
variable {x0 : TL J nL r} (hx0 : ∀ x', posOf n' (posTL Fr x') = posOf n' (posTL Fr x0) → x' = x0)
  (c0 : Fin (r + K))

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.sum_add_single {ι : Type} [DecidableEq ι] {n : ℕ} (f : ι × Fin n →₀ ℕ) (x0 x : ι) (a : Fin n) :
    ∑ a' : Fin n, (f + Finsupp.single (x0, a) 1 : ι × Fin n →₀ ℕ) (x, a') = ∑ a' : Fin n, f (x, a') + if x = x0 then 1 else 0 := by sorry
