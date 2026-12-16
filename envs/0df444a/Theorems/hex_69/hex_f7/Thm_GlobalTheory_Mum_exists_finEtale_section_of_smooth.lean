-- Prove2me | Theorems.hex_69.hex_f7.Thm_GlobalTheory_Mum_exists_finEtale_section_of_smooth
-- name    : GlobalTheory.Mum.exists_finEtale_section_of_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:56:11.438821+00:00
-- url     : https://prove2.me/theorems/69f71c3d-c7cc-59ef-a5d3-6c4c4da770a2
-- title:
--   Mum: exists fin Etale section of smooth
-- statement:
--   The Mum construction uses the exists fin Etale section of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteEtaleSectionOfSmoothClosedFibre.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteEtaleSectionOfSmoothClosedFibre.lean#L15-L26

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_46.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparablePointSmoothLocalRingOpenStatement
import Definitions.hex_fb.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleLocalExtResidueFieldSeparableStatement
import Definitions.hex_59.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionWithRangeInOpenStatement
import Definitions.hex_ab.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleSectionOfSmoothClosedFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_finEtale_section_of_smooth : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) → ∀ (U : Over (Sp R)), Smooth U.hom → ∀ O : U.left.Opens, (∃ u ∈ O, U.hom u = closedPoint R) → ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (_ : IsLocalRing R') (ρ : R →+* R') (a : Sp R' ⟶ U.left), FinExt ρ ∧ ρ.Etale ∧ a ≫ U.hom = spMap ρ ∧ Set.range a ⊆ O := by sorry
