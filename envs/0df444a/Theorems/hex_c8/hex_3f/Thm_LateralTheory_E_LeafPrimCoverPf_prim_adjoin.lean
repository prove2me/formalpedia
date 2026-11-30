-- Prove2me | Theorems.hex_c8.hex_3f.Thm_LateralTheory_E_LeafPrimCoverPf_prim_adjoin
-- name    : LateralTheory.E.LeafPrimCoverPf.prim_adjoin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:33:24.923134+00:00
-- url     : https://prove2.me/theorems/c83fdec3-2cef-5687-a435-fdfd9a8c8e53
-- title:
--   Leaf Prim Cover Pf: prim adjoin
-- statement:
--   The Leaf Prim Cover Pf construction uses the prim adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPrimCoverPf.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPrimCoverPf.lean#L51-L57

import Definitions.hex_16.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneSpecPf
import Definitions.hex_c0.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafPrimCoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafPrimCoverPf

theorem LateralTheory.E.LeafPrimCoverPf.prim_adjoin (A : Type) [CommRing A] (q : ℕ) [NeZero q] (hq : IsUnit (q : A)) :
    Nonempty (Prim q (AdjoinRoot (cyclotomic q A))) := by sorry
