-- Prove2me | Theorems.hex_c6.hex_4d.Thm_LateralTheory_E_LeafSurj0Pf_LeafSurj0_of
-- name    : LateralTheory.E.LeafSurj0Pf.LeafSurj0_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:51:19.819897+00:00
-- url     : https://prove2.me/theorems/c64db8eb-95ec-5426-91bb-08cbbe755279
-- title:
--   Leaf Surj0 Pf: Leaf Surj0 of
-- statement:
--   The Leaf Surj0 Pf construction uses the Leaf Surj0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CovOfPoints.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CovOfPoints.lean#L34-L44

import Definitions.hex_6b.hex_42.Def_Development_EtaleCohomology_EtaleSheaves_LeafDegCut
import Definitions.hex_9f.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_CovOfPoints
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafSurj0Pf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut

theorem LateralTheory.E.LeafSurj0Pf.LeafSurj0_of (hW : LeafSurj0W) (hV : LeafSurj0V) : LateralTheory.E.LeafDegCut.LeafSurj0 := by sorry
