-- Prove2me | Theorems.hex_54.hex_c1.Thm_LateralTheory_CohomologicalPurity_Cl_LeafGenKer_of
-- name    : LateralTheory.CohomologicalPurity.Cl.LeafGenKer_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:28.611633+00:00
-- url     : https://prove2.me/theorems/54c15967-12da-58ae-863d-0736e61be839
-- title:
--   Cl: Leaf Gen Ker of
-- statement:
--   The Cl construction uses the Leaf Gen Ker of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGenKerPf.lean#L78-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGenKerPf.lean#L78-L94

import Definitions.hex_e4.hex_7e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGenPf
import Definitions.hex_9c.hex_a1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGenKerPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.Cl.LeafGenKer_of : LeafGenKer := by sorry
