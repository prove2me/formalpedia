-- Prove2me | Theorems.hex_ba.hex_c8.Thm_P2M_LateralTheory_CohomologicalPurity_dbl_inl_map__ec23d9ada42c
-- name    : P2M_LateralTheory_CohomologicalPurity_dbl_inl_map__ec23d9ada42c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:50:47.563912+00:00
-- url     : https://prove2.me/theorems/bac8f590-8770-57af-be14-c252aac0a8aa
-- title:
--   P2 M Lateral Theory Cohomological Purity dbl inl map  ec23d9ada42c: P2 M Lateral Theory Cohomological Purity dbl inl map  ec23d9ada42c
-- statement:
--   The P2 M Lateral Theory Cohomological Purity dbl inl map  ec23d9ada42c construction uses the P2 M Lateral Theory Cohomological Purity dbl inl map  ec23d9ada42c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L109-L110

import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Definitions.hex_d8.hex_3d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcDegPf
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
variable (R : Type) [CommRing R]

theorem P2M_LateralTheory_CohomologicalPurity_dbl_inl_map__ec23d9ada42c {P' P : Arrow Spc} (φ : P' ⟶ P) : dbl.inl P' ≫ dbl.map φ = φ.right ≫ dbl.inl P := by sorry

alias «LateralTheory».«CohomologicalPurity».«dbl».«inl_map'» := P2M_LateralTheory_CohomologicalPurity_dbl_inl_map__ec23d9ada42c
