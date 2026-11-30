-- Prove2me | Theorems.hex_8d.hex_31.Thm_LateralTheory_E_LeafClosedSHPosPf_sub_of_empty
-- name    : LateralTheory.E.LeafClosedSHPosPf.sub_of_empty
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:56:09.562617+00:00
-- url     : https://prove2.me/theorems/8d3135ab-2a4c-5d63-8166-780b89f80b35
-- title:
--   Leaf Closed SHPos Pf: sub of empty
-- statement:
--   The Leaf Closed SHPos Pf construction uses the sub of empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedSHPosPf.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedSHPosPf.lean#L58-L68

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

theorem LateralTheory.E.LeafClosedSHPosPf.sub_of_empty (hy : Hyps) (R : Type) [CommRing R] (F : Shv R) (W : Scheme.{0}) [IsEmpty W] (n : ℤ)
    (hn : 0 < n) : Subsingleton (H R (sch.obj W) F n) := by sorry
