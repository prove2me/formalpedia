-- Prove2me | Theorems.hex_97.hex_5d.Thm_LateralTheory_E_LeafKill1V2Cut_rT_eq_zero_of_ptA
-- name    : LateralTheory.E.LeafKill1V2Cut.rT_eq_zero_of_ptA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:39:50.570249+00:00
-- url     : https://prove2.me/theorems/975df375-028a-562e-8838-622cb4489841
-- title:
--   Leaf Kill1 V2 Cut: r T eq zero of pt A
-- statement:
--   The Leaf Kill1 V2 Cut construction uses the r T eq zero of pt A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RTEqZeroOfPtA.lean#L20-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RTEqZeroOfPtA.lean#L20-L38

import Definitions.hex_17.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafKill1Of
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Definitions.hex_60.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_RTEqZeroOfPtA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafKill1V2Cut
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut

theorem LateralTheory.E.LeafKill1V2Cut.rT_eq_zero_of_ptA (q : ℕ) (i : ℤ) {Y B W : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) (U : B.Etale) {A : Type}
    [CommRing A] (t : Sp A ⟶ U.left) (m : ℤ) (y : Hrel (ZMod q) (sch.map (prU p ι U)) (tw q i) m)
    (h : LateralTheory.E.LeafKill1Pf.ptA q i p ι U t m y = 0) : LateralTheory.E.SecondDegreeKilling.rT q i p ι U t m y = 0 := by sorry
