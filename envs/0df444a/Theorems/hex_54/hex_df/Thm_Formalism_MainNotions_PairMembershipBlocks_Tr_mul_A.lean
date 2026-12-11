-- Prove2me | Theorems.hex_54.hex_df.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_mul_A
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.mul_A
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:09:55.993401+00:00
-- url     : https://prove2.me/theorems/54df4e3e-61e6-5af3-bf6a-b8e51cf95c60
-- title:
--   Tr: mul A
-- statement:
--   The Tr construction uses the mul A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L454-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L454-L460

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
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
  {x0 : TL J nL r} (hx0 : ∀ x', posOf n' (posTL Fr x') = posOf n' (posTL Fr x0) → x' = x0)
include hx0

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.mul_A (c0 : Fin (r + K)) (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ)
    (h : rho (x0, c0) + 1 < lowP Fr p x0) (F : MvPolynomial (TV n' (m + 1)) (KK O)) :
    levImg Fr p hk nL (Function.update rho (x0, c0) (rho (x0, c0) + 1)) dPl dNo (X (aVar Fr hk nL x0 c0) * F) =
      levImg Fr p hk nL rho dPl dNo F := by sorry
