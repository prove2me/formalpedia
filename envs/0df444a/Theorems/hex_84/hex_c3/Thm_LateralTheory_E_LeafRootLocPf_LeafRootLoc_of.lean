-- Prove2me | Theorems.hex_84.hex_c3.Thm_LateralTheory_E_LeafRootLocPf_LeafRootLoc_of
-- name    : LateralTheory.E.LeafRootLocPf.LeafRootLoc_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:02.451195+00:00
-- url     : https://prove2.me/theorems/84c3f183-d7d3-5934-b639-7b8ea68d2a34
-- title:
--   Leaf Root Loc Pf: Leaf Root Loc of
-- statement:
--   The Leaf Root Loc Pf construction uses the Leaf Root Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRootLocPf.lean#L58-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRootLocPf.lean#L58-L80

import Definitions.hex_22.hex_88.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassRootLocalization
import Definitions.hex_43.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_LeafRootLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRootLocPf

theorem LateralTheory.E.LeafRootLocPf.LeafRootLoc_of : LateralTheory.E.ChernClassRootLocalization.LeafRootLoc := by sorry
