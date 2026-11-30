-- Prove2me | Theorems.hex_b9.hex_e3.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafHKSplit_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafHKSplit_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:32.80588+00:00
-- url     : https://prove2.me/theorems/b9e345cb-7613-55b9-af47-6ef95a03f0c4
-- title:
--   Tube Cut: Leaf HKSplit of
-- statement:
--   The Tube Cut construction uses the Leaf HKSplit of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHKSplitPf.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHKSplitPf.lean#L101-L104

import Definitions.hex_8a.hex_6c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelPf
import Definitions.hex_a4.hex_61.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHKSplitPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafHKSplit_of : LeafHKSplit := by sorry
