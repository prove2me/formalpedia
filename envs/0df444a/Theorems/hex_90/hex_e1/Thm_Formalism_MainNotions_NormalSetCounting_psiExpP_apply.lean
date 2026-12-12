-- Prove2me | Theorems.hex_90.hex_e1.Thm_Formalism_MainNotions_NormalSetCounting_psiExpP_apply
-- name    : Formalism.MainNotions.NormalSetCounting.psiExpP_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T21:59:13.422187+00:00
-- url     : https://prove2.me/theorems/90e1ede8-69ef-58ce-aaaa-c79eaf8c59d2
-- title:
--   Normal Set Counting: psi Exp P apply
-- statement:
--   The Normal Set Counting construction uses the psi Exp P apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/PlMonPsiExpPAdd.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/PlMonPsiExpPAdd.lean#L41-L53

import Definitions.hex_6b.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_TlNonempty
import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight
import Definitions.hex_1b.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_PlMonPsiExpPAdd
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
open Formalism Formalism.MainNotions Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
variable {Fr nL}

theorem Formalism.MainNotions.NormalSetCounting.psiExpP_apply {L₁ N₁ : ℕ} (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (hJ : J = Fr.J)
    (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (a : TL J nL r × Fin r →₀ ℕ) (x : TL J nL r) (a' : Fin r) :
    psiExpP Fr p hk nL a (plVar Fr hk nL x a') = lowP Fr p x * a (x, a') := by sorry
