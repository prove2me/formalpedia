-- Prove2me | Theorems.hex_54.hex_e1.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_jr
-- name    : LateralTheory.CohomologicalPurity.EquivalenceOfExcision.jr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:43:25.017027+00:00
-- url     : https://prove2.me/theorems/54e1fdc2-0039-48b3-b38b-e7c5d7d98e4a
-- title:
--   Equivalence Of Excision: jr
-- statement:
--   The Equivalence Of Excision construction uses the jr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEqvOfExcPf.lean#L74-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEqvOfExcPf.lean#L74-L74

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

theorem LateralTheory.CohomologicalPurity.EquivalenceOfExcision.jr : jj φ ≫ rr φ = 𝟙 _ := by sorry
