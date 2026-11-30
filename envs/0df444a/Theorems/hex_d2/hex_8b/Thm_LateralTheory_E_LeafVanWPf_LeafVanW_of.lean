-- Prove2me | Theorems.hex_d2.hex_8b.Thm_LateralTheory_E_LeafVanWPf_LeafVanW_of
-- name    : LateralTheory.E.LeafVanWPf.LeafVanW_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:30.277452+00:00
-- url     : https://prove2.me/theorems/d28b6cfc-a321-55e8-8477-53870ddf2fa9
-- title:
--   Leaf Van WPf: Leaf Van W of
-- statement:
--   The Leaf Van WPf construction uses the Leaf Van W of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanWPf.lean#L162-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanWPf.lean#L162-L200

import Definitions.hex_fb.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanStalk
import Definitions.hex_e5.hex_45.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanWPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafVanWPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafVan0Pf

theorem LateralTheory.E.LeafVanWPf.LeafVanW_of : LeafVanW := by sorry
