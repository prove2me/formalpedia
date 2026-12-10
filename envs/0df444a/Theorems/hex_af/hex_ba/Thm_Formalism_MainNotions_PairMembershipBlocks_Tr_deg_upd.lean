-- Prove2me | Theorems.hex_af.hex_ba.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_deg_upd
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.deg_upd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:09:56.199814+00:00
-- url     : https://prove2.me/theorems/afbad906-98a7-5cda-ad91-93ce4a48fcf0
-- title:
--   Tr: deg upd
-- statement:
--   The Tr construction uses the deg upd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L287-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L287-L294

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

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.deg_upd {ι : Type} [DecidableEq ι] (S d : ι → ℕ) (x0 : ι) :
    (∀ x, S x = d x) ↔ ∀ x, (S x + if x = x0 then 1 else 0) = Function.update d x0 (d x0 + 1) x := by sorry
