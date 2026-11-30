-- Prove2me | Theorems.hex_88.hex_b6.Thm_LateralTheory_CohomologicalPurity_LeafExcFormal_of
-- name    : LateralTheory.CohomologicalPurity.LeafExcFormal_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:33:17.791743+00:00
-- url     : https://prove2.me/theorems/88b6cc8e-36f1-506c-8ebc-e3ab17bd45a2
-- title:
--   Cohomological Purity: Leaf Exc Formal of
-- statement:
--   The Cohomological Purity construction uses the Leaf Exc Formal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcFormalPf.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcFormalPf.lean#L60-L62

import Definitions.hex_fc.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPf
import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.LeafExcFormal_of (hI : LeafExcIdent) (hD : LeafExcDeg) : LeafExcFormal := by sorry
