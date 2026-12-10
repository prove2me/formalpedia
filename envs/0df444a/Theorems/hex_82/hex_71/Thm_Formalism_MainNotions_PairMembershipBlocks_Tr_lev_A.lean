-- Prove2me | Theorems.hex_82.hex_71.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_lev_A
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.lev_A
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:47:11.580492+00:00
-- url     : https://prove2.me/theorems/827198bf-7815-5a75-854c-f9b34fec9612
-- title:
--   Tr: lev A
-- statement:
--   The Tr construction uses the lev A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L385-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L385-L401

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

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.lev_A (c0 : Fin (r + K)) (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ)
    (h : rho (x0, c0) + 1 < lowP Fr p x0) (mo : TV n' (m + 1) →₀ ℕ) (c : KK O) :
    levImg Fr p hk nL (Function.update rho (x0, c0) (rho (x0, c0) + 1)) dPl dNo
        (monomial (mo + Finsupp.single (aVar Fr hk nL x0 c0) 1) c) =
      levImg Fr p hk nL rho dPl dNo (monomial mo c) := by sorry
