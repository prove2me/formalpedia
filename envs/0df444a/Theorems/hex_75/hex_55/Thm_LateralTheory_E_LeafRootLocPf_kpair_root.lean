-- Prove2me | Theorems.hex_75.hex_55.Thm_LateralTheory_E_LeafRootLocPf_kpair_root
-- name    : LateralTheory.E.LeafRootLocPf.kpair_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:49.095648+00:00
-- url     : https://prove2.me/theorems/7555d10d-6185-5f7c-a36c-649b2f71b230
-- title:
--   Leaf Root Loc Pf: kpair root
-- statement:
--   The Leaf Root Loc Pf construction uses the kpair root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRootLocPf.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRootLocPf.lean#L20-L24

import Definitions.hex_22.hex_88.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassRootLocalization
import Definitions.hex_43.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_LeafRootLocPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafRootLocPf

theorem LateralTheory.E.LeafRootLocPf.kpair_root {A : Type} [CommRing A] (q : ℕ) [NeZero q] (c : A) (hc : c * q = 1) (u : A) :
    (kpair q c hc u).X ^ q = algebraMap A (kpair q c hc u).Ring u := by sorry
