-- Prove2me | Theorems.hex_59.hex_b4.Thm_LateralTheory_E_LeafIrredPf_LeafIrred_of
-- name    : LateralTheory.E.LeafIrredPf.LeafIrred_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:51:51.457218+00:00
-- url     : https://prove2.me/theorems/59b46cb3-c83e-4efb-9665-1a6b70350870
-- title:
--   Leaf Irred Pf: Leaf Irred of
-- statement:
--   The Leaf Irred Pf construction uses the Leaf Irred of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIrredPf.lean#L30-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIrredPf.lean#L30-L50

import Definitions.hex_23.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendVCut
import Definitions.hex_8d.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafIrredPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.LeafIrredPf

theorem LateralTheory.E.LeafIrredPf.LeafIrred_of : LeafIrred := by sorry
