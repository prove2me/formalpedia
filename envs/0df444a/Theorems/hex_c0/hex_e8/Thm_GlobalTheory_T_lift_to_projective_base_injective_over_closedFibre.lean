-- Prove2me | Theorems.hex_c0.hex_e8.Thm_GlobalTheory_T_lift_to_projective_base_injective_over_closedFibre
-- name    : GlobalTheory.T.lift_to_projective_base_injective_over_closedFibre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:36:17.776457+00:00
-- url     : https://prove2.me/theorems/c0e87903-9e06-5a5d-a1d3-db4fd7aec8ed
-- title:
--   T: lift to projective base injective over closed Fibre
-- statement:
--   The T construction uses the lift to projective base injective over closed Fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftToProjectiveBaseInjectiveOverClosedFibreStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftToProjectiveBaseInjectiveOverClosedFibreStatement.lean#L11-L12

import Mathlib
import Definitions.hex_ef.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftToProjectiveBaseInjectiveOverClosedFibre
import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_7c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftToProjectiveBaseInjectiveOverClosedFibreStatement
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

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

theorem GlobalTheory.T.lift_to_projective_base_injective_over_closedFibre : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) → ∀ (M : Modif R) (G' : Over M.S) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ E : Emb M.π G', ∀ z w : E.H.toScheme, M.π (G'.hom (E.H.ι z)) = closedPoint R → pullback.lift E.f (E.H.ι ≫ G'.hom) E.f_over w = pullback.lift E.f (E.H.ι ≫ G'.hom) E.f_over z → w = z := by sorry
