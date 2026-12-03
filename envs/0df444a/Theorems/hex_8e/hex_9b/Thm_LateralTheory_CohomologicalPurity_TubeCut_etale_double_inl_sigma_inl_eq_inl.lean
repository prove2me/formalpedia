-- Prove2me | Theorems.hex_8e.hex_9b.Thm_LateralTheory_CohomologicalPurity_TubeCut_etale_double_inl_sigma_inl_eq_inl
-- name    : LateralTheory.CohomologicalPurity.TubeCut.etale_double_inl_sigma_inl_eq_inl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:01:27.169272+00:00
-- url     : https://prove2.me/theorems/8e9ba17c-bad9-5b7e-bc0b-bfc0b88a00ea
-- title:
--   Tube Cut: etale double inl sigma inl eq inl
-- statement:
--   The Tube Cut construction uses the etale double inl sigma inl eq inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcOfEqvPfSq.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcOfEqvPfSq.lean#L9-L10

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

theorem LateralTheory.CohomologicalPurity.TubeCut.etale_double_inl_sigma_inl_eq_inl : dbl.inl (QQ φ) ≫ sig φ ≫ dbl.inl (QQ φ) = dbl.inl (QQ φ) := by sorry
