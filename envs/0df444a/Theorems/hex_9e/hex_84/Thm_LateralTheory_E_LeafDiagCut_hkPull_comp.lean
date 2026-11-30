-- Prove2me | Theorems.hex_9e.hex_84.Thm_LateralTheory_E_LeafDiagCut_hkPull_comp
-- name    : LateralTheory.E.LeafDiagCut.hkPull_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:36:05.022384+00:00
-- url     : https://prove2.me/theorems/9e84440e-2e45-585f-819f-87bdabf2b041
-- title:
--   Leaf Diag Cut: hk Pull comp
-- statement:
--   The Leaf Diag Cut construction uses the hk Pull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiagCut.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiagCut.lean#L23-L27

import Definitions.hex_ad.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_CupUnitChernKummerLaws
import Definitions.hex_16.hex_dd.Def_Development_EtaleCohomology_EtaleSheaves_LeafDiagCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafDiagCut

theorem LateralTheory.E.LeafDiagCut.hkPull_comp {R : Type} [CommRing R] {K L M : Cx R} (a : K ⟶ L) (b : L ⟶ M) (F : Shv R) (n : ℤ) (x : HK R M F n) :
    HK.pull R (a ≫ b) F n x = HK.pull R a F n (HK.pull R b F n x) := by sorry
