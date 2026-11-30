-- Prove2me | Theorems.hex_d4.hex_07.Thm_LateralTheory_E_LeafHalf1Pf_span_mulVec_le
-- name    : LateralTheory.E.LeafHalf1Pf.span_mulVec_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:23.711835+00:00
-- url     : https://prove2.me/theorems/d40777e4-14ac-505a-bbf1-e9de9c15c135
-- title:
--   Leaf Half1 Pf: span mul Vec le
-- statement:
--   The Leaf Half1 Pf construction uses the span mul Vec le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L36-L41

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf

theorem LateralTheory.E.LeafHalf1Pf.span_mulVec_le {m k : ℕ} {A : Type} [CommRing A] (M : Matrix (Fin m) (Fin k) A) (v : Fin k → A) :
    Ideal.span (Set.range (M.mulVec v)) ≤ Ideal.span (Set.range v) := by sorry
