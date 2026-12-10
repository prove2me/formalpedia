-- Prove2me | Theorems.hex_d8.hex_2d.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_block_Bno
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.block_Bno
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T06:34:19.76325+00:00
-- url     : https://prove2.me/theorems/d82de705-6240-55d2-9d9d-7999e4235bb6
-- title:
--   Tr: block Bno
-- statement:
--   The Tr construction uses the block Bno property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L413-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L413-L419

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

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.block_Bno (b : Fin K) (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ)
    (h : rho (x0, Fin.natAdd r b) + 1 = lowP Fr p x0) (mo : TV n' (m + 1) →₀ ℕ) (hL : InLow Fr p hk nL rho mo) :
    InBlock Fr p hk nL dPl (Function.update dNo x0 (dNo x0 + 1))
        (mo + Finsupp.single (aVar Fr hk nL x0 (Fin.natAdd r b)) 1) ↔ InBlock Fr p hk nL dPl dNo mo := by sorry
