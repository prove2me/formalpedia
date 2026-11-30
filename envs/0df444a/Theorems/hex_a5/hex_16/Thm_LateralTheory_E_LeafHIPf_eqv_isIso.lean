-- Prove2me | Theorems.hex_a5.hex_16.Thm_LateralTheory_E_LeafHIPf_eqv_isIso
-- name    : LateralTheory.E.LeafHIPf.eqv_isIso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:11.490781+00:00
-- url     : https://prove2.me/theorems/a5164ea1-4edf-5e78-b0a5-ee62d01a24a2
-- title:
--   Leaf HIPf: eqv is Iso
-- statement:
--   The Leaf HIPf construction uses the eqv is Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafHIPf.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafHIPf.lean#L21-L23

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

theorem LateralTheory.E.LeafHIPf.eqv_isIso {R : Type} [CommRing R] {X Y : Scheme.{0}} (a : X ⟶ Y) [IsIso a] (F : Shv R) :
    Eqv R (sch.map a) F := by sorry
