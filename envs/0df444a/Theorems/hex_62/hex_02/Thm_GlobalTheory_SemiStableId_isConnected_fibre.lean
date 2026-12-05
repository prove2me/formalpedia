-- Prove2me | Theorems.hex_62.hex_02.Thm_GlobalTheory_SemiStableId_isConnected_fibre
-- name    : GlobalTheory.SemiStableId.isConnected_fibre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:45:00.164672+00:00
-- url     : https://prove2.me/theorems/6202455b-9deb-56f0-9fb7-ca47de44ecca
-- title:
--   Semi Stable Id: is Connected fibre
-- statement:
--   The Semi Stable Id construction uses the is Connected fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemiAbelianIdentityComponent.lean#L54-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemiAbelianIdentityComponent.lean#L54-L71

import Mathlib
import Definitions.hex_57.hex_ed.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsThetaMeanSquareNorm_a4389dd56d14ec00
import Definitions.hex_97.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSemiStable
import Definitions.hex_6c.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IdentityComponentOpen_d12b41cbe53351ef
import Definitions.hex_29.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIsoOfIsOpenImmersionOfGeometricallyConnected
import Definitions.hex_61.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfSection
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_ef.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianIdentityComponent
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.CxPts GlobalTheory.Points
open scoped CategoryTheory.Obj
open GlobalTheory.MBLit
noncomputable section
open GlobalTheory GlobalTheory.SemiStableId
variable {S : Scheme.{0}} {G G₀ : Over S} [GrpObj G] (j : G₀ ⟶ G)

theorem GlobalTheory.SemiStableId.isConnected_fibre [IsOpenImmersion j.left] (hr : RangeIsId j) (s : S) :
    _root_.IsConnected (G₀.hom ⁻¹' {s}) := by sorry
