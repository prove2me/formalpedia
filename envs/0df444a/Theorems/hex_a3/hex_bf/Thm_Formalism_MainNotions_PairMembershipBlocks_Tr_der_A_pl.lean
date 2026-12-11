-- Prove2me | Theorems.hex_a3.hex_bf.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_der_A_pl
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.der_A_pl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T06:34:25.487209+00:00
-- url     : https://prove2.me/theorems/a3bf27e8-5981-5a6f-a3c8-7f520d33faa4
-- title:
--   Tr: der A pl
-- statement:
--   The Tr construction uses the der A pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L542-L574
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L542-L574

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

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.der_A_pl (a : Fin r) (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ)
    (h : rho (x0, Fin.castAdd K a) + 1 < lowP Fr p x0) (F : MvPolynomial (TV n' (m + 1)) (KK O)) :
    levImg Fr p hk nL rho dPl dNo (pderiv (aVar Fr hk nL x0 (Fin.castAdd K a)) F) =
      ((rho (x0, Fin.castAdd K a) + 1 : ℕ) : KK O) •
        levImg Fr p hk nL (Function.update rho (x0, Fin.castAdd K a) (rho (x0, Fin.castAdd K a) + 1)) dPl dNo F +
      ((lowP Fr p x0 : ℕ) : KK O) • (X (x0, a) * pderiv (x0, a)
        (levImg Fr p hk nL (Function.update rho (x0, Fin.castAdd K a) (rho (x0, Fin.castAdd K a) + 1)) dPl dNo F)) := by sorry
