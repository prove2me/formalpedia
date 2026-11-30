-- Prove2me | Theorems.hex_5d.hex_97.Thm_LateralTheory_E_LeafClosedPf_LeafClosed_of
-- name    : LateralTheory.E.LeafClosedPf.LeafClosed_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:39.546559+00:00
-- url     : https://prove2.me/theorems/5d97f08c-1d02-5057-ae1c-5f4d70e747fb
-- title:
--   Leaf Closed Pf: Leaf Closed of
-- statement:
--   The Leaf Closed Pf construction uses the Leaf Closed of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedPf.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedPf.lean#L8-L14

import Definitions.hex_e8.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeoCut
import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafClosedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedPf

theorem LateralTheory.E.LeafClosedPf.LeafClosed_of : LateralTheory.E.LeafGeoCut.LeafClosed := by sorry
