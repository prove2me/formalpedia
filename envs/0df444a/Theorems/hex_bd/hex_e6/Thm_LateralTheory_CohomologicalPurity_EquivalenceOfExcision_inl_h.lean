-- Prove2me | Theorems.hex_bd.hex_e6.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_inl_h
-- name    : LateralTheory.CohomologicalPurity.EquivalenceOfExcision.inl_h
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:37.62919+00:00
-- url     : https://prove2.me/theorems/bde64b40-db7d-4764-8655-8cea62609bde
-- title:
--   Equivalence Of Excision: inl h
-- statement:
--   The Equivalence Of Excision construction uses the inl h property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEqvOfExcPf.lean#L88-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEqvOfExcPf.lean#L88-L88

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

theorem LateralTheory.CohomologicalPurity.EquivalenceOfExcision.inl_h : dbl.inl P' ≫ hh φ = ii φ := by sorry
