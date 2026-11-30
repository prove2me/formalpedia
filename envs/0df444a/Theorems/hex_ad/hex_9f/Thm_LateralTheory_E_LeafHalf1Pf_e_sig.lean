-- Prove2me | Theorems.hex_ad.hex_9f.Thm_LateralTheory_E_LeafHalf1Pf_e_sig
-- name    : LateralTheory.E.LeafHalf1Pf.e_sig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:56:07.469064+00:00
-- url     : https://prove2.me/theorems/ad9f28eb-e984-58a0-8458-de90b9ab3970
-- title:
--   Leaf Half1 Pf: e sig
-- statement:
--   The Leaf Half1 Pf construction uses the e sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L171-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L171-L173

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

theorem LateralTheory.E.LeafHalf1Pf.e_sig (a b : ℕ) : sig a b ≫ glNat (a + b) = pr1 a b ≫ blockNat a b := by sorry
