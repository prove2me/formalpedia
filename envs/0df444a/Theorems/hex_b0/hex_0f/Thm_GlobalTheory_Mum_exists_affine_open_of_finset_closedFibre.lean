-- Prove2me | Theorems.hex_b0.hex_0f.Thm_GlobalTheory_Mum_exists_affine_open_of_finset_closedFibre
-- name    : GlobalTheory.Mum.exists_affine_open_of_finset_closedFibre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:01:40.553609+00:00
-- url     : https://prove2.me/theorems/b00fcf70-4049-5cb6-b220-a094991cd052
-- title:
--   Mum: exists affine open of finset closed Fibre
-- statement:
--   The Mum construction uses the exists affine open of finset closed Fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineOpenFinsetClosedFibreSemiAbelian.lean#L17-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineOpenFinsetClosedFibreSemiAbelian.lean#L17-L96

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_74.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleSectionOfSmoothClosedFibreStatement
import Definitions.hex_ef.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineOpenDescendingFiniteFreeBaseChangeStatement
import Definitions.hex_3d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenTranslationsMovingClosedPointsIntoOpenStatement
import Definitions.hex_d0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateBaseChangeAffineOpenStatement
import Definitions.hex_31.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineOpenFinsetClosedFibreSemiAbelian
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

theorem GlobalTheory.Mum.exists_affine_open_of_finset_closedFibre :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) →
    ∀ (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ s : Finset G.left,
    (∀ x ∈ s, G.hom x = closedPoint R) → ∃ O : G.left.Opens, IsAffineOpen O ∧ ∀ x ∈ s, x ∈ O := by sorry
