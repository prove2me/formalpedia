-- Prove2me | Theorems.hex_c8.hex_03.Thm_LateralTheory_E_LZProperCut_noeth_of
-- name    : LateralTheory.E.LZProperCut.noeth_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:53.505801+00:00
-- url     : https://prove2.me/theorems/c803d38e-f1b5-434c-9526-1b249c8ca893
-- title:
--   LZProper Cut: noeth of
-- statement:
--   The LZProper Cut construction uses the noeth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZProperCut.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZProperCut.lean#L32-L44

import Definitions.hex_1d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_LineZeroCut
import Definitions.hex_66.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LZProperCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.LineZeroCut
open LateralTheory LateralTheory.E LateralTheory.E.LZProperCut

theorem LateralTheory.E.LZProperCut.noeth_of (hS : LZStein) (hH : LZHensFinite) (hP : LZPreimage) (hF : LZFibre)
    (A : Type) [CommRing A] [IsLocalRing A] [HenselianLocalRing A] [IsNoetherianRing A] {X : Scheme.{0}}
    (r : X ⟶ Spec (CommRingCat.of A)) (hr : IsProper r) (hX : ConnectedSpace X) :
    PreconnectedSpace ↑(pullback r (cpt A)) := by sorry
