-- Prove2me | Theorems.hex_ba.hex_f3.Thm_Formalism_MainNotions_TestSideCounting_SPR_map
-- name    : Formalism.MainNotions.TestSideCounting.SPR_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:53:53.428048+00:00
-- url     : https://prove2.me/theorems/baf3a9c0-d877-5d09-af83-784a37b2a424
-- title:
--   Test Side Counting: SPR map
-- statement:
--   The Test Side Counting construction uses the SPR map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstSPtrue.lean#L148-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstSPtrue.lean#L148-L151

import Definitions.hex_0e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstDtop
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders MvPolynomial

theorem Formalism.MainNotions.TestSideCounting.SPR_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (p : ℕ) {n' r k : ℕ} [NeZero n']
    (F : Frames n' r) (hrk : r ≤ k) (c' Q : ℕ) : map f (SPR R p F hrk c' Q) = SPR R' p F hrk c' Q := by sorry
