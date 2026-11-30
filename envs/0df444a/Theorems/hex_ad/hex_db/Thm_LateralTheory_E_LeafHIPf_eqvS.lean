-- Prove2me | Theorems.hex_ad.hex_db.Thm_LateralTheory_E_LeafHIPf_eqvS
-- name    : LateralTheory.E.LeafHIPf.eqvS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:29.376133+00:00
-- url     : https://prove2.me/theorems/addb764a-1f2b-54b7-ac29-c9e20eaf7718
-- title:
--   Leaf HIPf: eqv S
-- statement:
--   The Leaf HIPf construction uses the eqv S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafHIPf.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafHIPf.lean#L25-L27

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_09.hex_fe.Def_Development_EtaleCohomology_EtaleSheaves_LeafHIPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafHIPf

theorem LateralTheory.E.LeafHIPf.eqvS {R : Type} [CommRing R] {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (F : Shv R)
    (ha : Eqv R (sch.map a) F) (hb : Eqv R (sch.map b) F) : Eqv R (sch.map (a ≫ b)) F := by sorry
