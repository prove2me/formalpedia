-- Prove2me | Theorems.hex_4c.hex_87.Thm_LateralTheory_E_LeafHalf1Pf_rhoP_pr
-- name    : LateralTheory.E.LeafHalf1Pf.rhoP_pr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:20.938668+00:00
-- url     : https://prove2.me/theorems/4c87a45e-d29d-4df0-b639-712c34ddda06
-- title:
--   Leaf Half1 Pf: rho P pr
-- statement:
--   The Leaf Half1 Pf construction uses the rho P pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L240-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L240-L241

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

theorem LateralTheory.E.LeafHalf1Pf.rhoP_pr (a b : ℕ) : rhoP a b ≫ PGL.pr a = ofCatMap (pr1 a b) ≫ ofCatMap (fstNat _ _) := by sorry
