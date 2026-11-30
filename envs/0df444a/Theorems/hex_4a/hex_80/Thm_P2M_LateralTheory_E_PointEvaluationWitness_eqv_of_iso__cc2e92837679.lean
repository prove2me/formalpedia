-- Prove2me | Theorems.hex_4a.hex_80.Thm_P2M_LateralTheory_E_PointEvaluationWitness_eqv_of_iso__cc2e92837679
-- name    : P2M_LateralTheory_E_PointEvaluationWitness_eqv_of_iso__cc2e92837679
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:04:28.896922+00:00
-- url     : https://prove2.me/theorems/4a800bac-aca8-5dbb-a91f-06db123e4eab
-- title:
--   P2 M Lateral Theory E Point Evaluation Witness eqv of iso  cc2e92837679: P2 M Lateral Theory E Point Evaluation Witness eqv of iso  cc2e92837679
-- statement:
--   The P2 M Lateral Theory E Point Evaluation Witness eqv of iso  cc2e92837679 construction uses the P2 M Lateral Theory E Point Evaluation Witness eqv of iso  cc2e92837679 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointEvaluationWitness.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointEvaluationWitness.lean#L14-L16

import Definitions.hex_5a.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_ClosedPointLifts_ClosedLift
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeZeroPf
import Definitions.hex_49.hex_d6.Def_Development_EtaleCohomology_EtaleSheaves_PointEvaluationWitness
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
open LateralTheory LateralTheory.E LateralTheory.E.PointEvaluationWitness
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.SecondDegreeKilling LateralTheory.E.LeafPtWPf

theorem P2M_LateralTheory_E_PointEvaluationWitness_eqv_of_iso__cc2e92837679 {R : Type} [CommRing R] {E' E : Spc} (f : E' ⟶ E) [IsIso f] (F : Shv R) : Eqv R f F := by sorry

alias «LateralTheory».«E».«PointEvaluationWitness».«eqv_of_iso'» := P2M_LateralTheory_E_PointEvaluationWitness_eqv_of_iso__cc2e92837679
