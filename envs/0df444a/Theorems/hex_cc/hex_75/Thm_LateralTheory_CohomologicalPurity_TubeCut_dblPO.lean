-- Prove2me | Theorems.hex_cc.hex_75.Thm_LateralTheory_CohomologicalPurity_TubeCut_dblPO
-- name    : LateralTheory.CohomologicalPurity.TubeCut.dblPO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:45:03.034801+00:00
-- url     : https://prove2.me/theorems/cc75a4c6-1612-5c74-8132-2ca763f674db
-- title:
--   Tube Cut: dbl PO
-- statement:
--   The Tube Cut construction uses the dbl PO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChiSqProof.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChiSqProof.lean#L8-L9

import Definitions.hex_95.hex_a2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
import Definitions.hex_c0.hex_92.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChiSqProof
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.dblPO (A : Arrow Spc) : IsPushout A.hom A.hom (dbl.inl A) (dbl.inr A) := by sorry
