-- Prove2me | Theorems.hex_80.hex_ad.Thm_LateralTheory_E_LeafPrimCoverPf_etale_adjoin
-- name    : LateralTheory.E.LeafPrimCoverPf.etale_adjoin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:33:17.459985+00:00
-- url     : https://prove2.me/theorems/80ad2581-771f-5750-adac-d48513daee8a
-- title:
--   Leaf Prim Cover Pf: etale adjoin
-- statement:
--   The Leaf Prim Cover Pf construction uses the etale adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPrimCoverPf.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPrimCoverPf.lean#L31-L39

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

theorem LateralTheory.E.LeafPrimCoverPf.etale_adjoin (A : Type) [CommRing A] (q : ℕ) [NeZero q] (hq : IsUnit (q : A)) :
    Algebra.Etale A (AdjoinRoot (cyclotomic q A)) := by sorry
