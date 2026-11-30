-- Prove2me | Theorems.hex_8b.hex_c0.Thm_LateralTheory_CohomologicalPurity_Cl_LeafCmpId_pf
-- name    : LateralTheory.CohomologicalPurity.Cl.LeafCmpId_pf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:38:57.763246+00:00
-- url     : https://prove2.me/theorems/8bc04ca8-09eb-50c4-8a64-0f53b0581106
-- title:
--   Cl: Leaf Cmp Id pf
-- statement:
--   The Cl construction uses the Leaf Cmp Id pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCmpPfId.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCmpPfId.lean#L36-L37

import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCmpPf
import Definitions.hex_70.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCmpPfId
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.Cl.LeafCmpId_pf : LeafCmpId := by sorry
