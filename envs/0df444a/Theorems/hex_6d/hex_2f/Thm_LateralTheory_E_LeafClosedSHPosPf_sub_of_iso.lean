-- Prove2me | Theorems.hex_6d.hex_2f.Thm_LateralTheory_E_LeafClosedSHPosPf_sub_of_iso
-- name    : LateralTheory.E.LeafClosedSHPosPf.sub_of_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:56:13.343963+00:00
-- url     : https://prove2.me/theorems/6d2f48c9-6a5e-5f6c-a3c2-3e0afc03e9e6
-- title:
--   Leaf Closed SHPos Pf: sub of iso
-- statement:
--   The Leaf Closed SHPos Pf construction uses the sub of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedSHPosPf.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedSHPosPf.lean#L49-L56

import Definitions.hex_29.hex_17.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBPf
import Definitions.hex_d3.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LeafClosedSHPosPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial IsLocalRing GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedSHPosPf

theorem LateralTheory.E.LeafClosedSHPosPf.sub_of_iso {X Y : Scheme.{0}} (e : X ≅ Y) (R : Type) [CommRing R] (F : Shv R) (n : ℤ)
    (h : Subsingleton (H R (sch.obj Y) F n)) : Subsingleton (H R (sch.obj X) F n) := by sorry
