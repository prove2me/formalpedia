-- Prove2me | Theorems.hex_61.hex_a3.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_etale_mapping_cylinder_double_section_inr_comp
-- name    : LateralTheory.CohomologicalPurity.EquivalenceOfExcision.etale_mapping_cylinder_double_section_inr_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:43:05.940178+00:00
-- url     : https://prove2.me/theorems/61a30f02-3231-513e-a955-969eb1400917
-- title:
--   Equivalence Of Excision: etale mapping cylinder double section inr comp
-- statement:
--   The Equivalence Of Excision construction uses the etale mapping cylinder double section inr comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEqvOfExcPf.lean#L91-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEqvOfExcPf.lean#L91-L91

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
import Definitions.hex_61.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEqvOfExcPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC AlgebraicGeometry CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.EquivalenceOfExcision
variable (R : Type) [CommRing R]
variable {P' P : Arrow Spc} (φ : P' ⟶ P)
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.EquivalenceOfExcision.etale_mapping_cylinder_double_section_inr_comp : dbl.inr (Jr φ) ≫ ss φ = rr φ ≫ jj φ := by sorry
