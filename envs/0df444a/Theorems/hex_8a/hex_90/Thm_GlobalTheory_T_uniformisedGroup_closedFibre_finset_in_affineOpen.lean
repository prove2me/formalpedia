-- Prove2me | Theorems.hex_8a.hex_90.Thm_GlobalTheory_T_uniformisedGroup_closedFibre_finset_in_affineOpen
-- name    : GlobalTheory.T.uniformisedGroup_closedFibre_finset_in_affineOpen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:12:53.201741+00:00
-- url     : https://prove2.me/theorems/8a906fc8-af08-50bf-9202-32d0ed374384
-- title:
--   T: uniformised Group closed Fibre finset in affine Open
-- statement:
--   The T construction uses the uniformised Group closed Fibre finset in affine Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupClosedFibreFinsetInAffineOpenStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupClosedFibreFinsetInAffineOpenStatement.lean#L10-L11

import Mathlib
import Definitions.hex_95.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupClosedFibreFinsetInAffineOpen
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_29.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupClosedFibreFinsetInAffineOpenStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.uniformisedGroup_closedFibre_finset_in_affineOpen : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ U : Unif (maximalIdeal R) D A G, ∀ s : Finset G.left, (∀ x ∈ s, G.hom x = closedPoint R) → ∃ O : G.left.Opens, IsAffineOpen O ∧ ∀ x ∈ s, x ∈ O := by sorry
