-- Prove2me | Theorems.hex_48.hex_fa.Thm_LateralTheory_E_LeafNegPf_chains_isZero
-- name    : LateralTheory.E.LeafNegPf.chains_isZero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:44.833389+00:00
-- url     : https://prove2.me/theorems/48fadf09-3b06-50a1-b41b-5acf8ce2d555
-- title:
--   Leaf Neg Pf: chains is Zero
-- statement:
--   The Leaf Neg Pf construction uses the chains is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNegPf.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNegPf.lean#L8-L14

import Definitions.hex_6b.hex_42.Def_Development_EtaleCohomology_EtaleSheaves_LeafDegCut
import Definitions.hex_b1.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_LeafNegPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafNegPf

theorem LateralTheory.E.LeafNegPf.chains_isZero (R : Type) [CommRing R] (E : Spc) (n : ℤ) (hn : 0 < n) :
    IsZero (((chains R).obj E).X n) := by sorry
