-- Prove2me | Theorems.hex_ab.hex_29.Thm_LateralTheory_CohomologicalPurity_TubeCut_etale_double_inr_sigma_inl_eq_retraction_jj_inr
-- name    : LateralTheory.CohomologicalPurity.TubeCut.etale_double_inr_sigma_inl_eq_retraction_jj_inr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:01:00.201125+00:00
-- url     : https://prove2.me/theorems/ab292040-71e0-5426-b123-e83ee923570b
-- title:
--   Tube Cut: etale double inr sigma inl eq retraction jj inr
-- statement:
--   The Tube Cut construction uses the etale double inr sigma inl eq retraction jj inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcOfEqvPfSq.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcOfEqvPfSq.lean#L12-L15

import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf
import Definitions.hex_95.hex_a2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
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
variable {P' P : Arrow Spc} (φ : P' ⟶ P)

theorem LateralTheory.CohomologicalPurity.TubeCut.etale_double_inr_sigma_inl_eq_retraction_jj_inr : dbl.inr (QQ φ) ≫ sig φ ≫ dbl.inl (QQ φ) = (rr φ ≫ jj φ) ≫ dbl.inr (QQ φ) := by sorry
