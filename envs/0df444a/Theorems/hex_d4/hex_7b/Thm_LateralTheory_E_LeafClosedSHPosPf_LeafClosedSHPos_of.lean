-- Prove2me | Theorems.hex_d4.hex_7b.Thm_LateralTheory_E_LeafClosedSHPosPf_LeafClosedSHPos_of
-- name    : LateralTheory.E.LeafClosedSHPosPf.LeafClosedSHPos_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:47.263618+00:00
-- url     : https://prove2.me/theorems/d47b7c5b-00d0-40f0-b126-bbeaa4e11ee9
-- title:
--   Leaf Closed SHPos Pf: Leaf Closed SHPos of
-- statement:
--   The Leaf Closed SHPos Pf construction uses the Leaf Closed SHPos of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedSHPosPf.lean#L70-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedSHPosPf.lean#L70-L89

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

theorem LateralTheory.E.LeafClosedSHPosPf.LeafClosedSHPos_of : LateralTheory.E.LeafVanBPf.LeafClosedSHPos := by sorry
