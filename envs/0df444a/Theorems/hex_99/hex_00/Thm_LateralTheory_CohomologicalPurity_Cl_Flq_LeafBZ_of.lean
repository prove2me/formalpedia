-- Prove2me | Theorems.hex_99.hex_00.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_LeafBZ_of
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.LeafBZ_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:50.804656+00:00
-- url     : https://prove2.me/theorems/99008065-5366-58bb-8ad4-401ad3afa08b
-- title:
--   Flq: Leaf BZ of
-- statement:
--   The Flq construction uses the Leaf BZ of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafBZPf.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafBZPf.lean#L8-L21

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_9d.hex_5a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBZPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq

theorem LateralTheory.CohomologicalPurity.Cl.Flq.LeafBZ_of : LeafBZ := by sorry
