-- Prove2me | Theorems.hex_87.hex_d2.Thm_LateralTheory_E_LeafVanVPf_subsingleton_of_iso
-- name    : LateralTheory.E.LeafVanVPf.subsingleton_of_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:20.06621+00:00
-- url     : https://prove2.me/theorems/87d2455d-d5d6-54f4-9a1b-246a71cb3815
-- title:
--   Leaf Van VPf: subsingleton of iso
-- statement:
--   The Leaf Van VPf construction uses the subsingleton of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanVPf.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanVPf.lean#L43-L51

import Definitions.hex_fb.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanStalk
import Definitions.hex_a2.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanVPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafVanVPf

theorem LateralTheory.E.LeafVanVPf.subsingleton_of_iso {R : Type} [CommRing R] {K L : Cx R} (f : K ⟶ L) [IsIso f] (F : Shv R) (m : ℤ)
    (h : Subsingleton (HK R K F m)) : Subsingleton (HK R L F m) := by sorry
