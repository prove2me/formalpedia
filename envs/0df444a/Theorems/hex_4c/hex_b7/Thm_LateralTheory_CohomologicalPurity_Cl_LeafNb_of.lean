-- Prove2me | Theorems.hex_4c.hex_b7.Thm_LateralTheory_CohomologicalPurity_Cl_LeafNb_of
-- name    : LateralTheory.CohomologicalPurity.Cl.LeafNb_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:35:56.723892+00:00
-- url     : https://prove2.me/theorems/4cb72c60-e661-5e8d-a359-23c29d2454c7
-- title:
--   Cl: Leaf Nb of
-- statement:
--   The Cl construction uses the Leaf Nb of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbPf.lean#L67-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbPf.lean#L67-L67

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_c2.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNbPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite

theorem LateralTheory.CohomologicalPurity.Cl.LeafNb_of (hE : LateralTheory.CohomologicalPurity.LeafExc) : LateralTheory.CohomologicalPurity.Cl.LeafNb := by sorry
