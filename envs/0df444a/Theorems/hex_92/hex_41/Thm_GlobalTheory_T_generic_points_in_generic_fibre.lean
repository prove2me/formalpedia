-- Prove2me | Theorems.hex_92.hex_41.Thm_GlobalTheory_T_generic_points_in_generic_fibre
-- name    : GlobalTheory.T.generic_points_in_generic_fibre
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:11:45.07813+00:00
-- url     : https://prove2.me/theorems/9241270c-e2bc-56ee-9b49-c6bc2d8cf13a
-- title:
--   T: generic points in generic fibre
-- statement:
--   The T construction uses the generic points in generic fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericPointsInGenericFibreStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericPointsInGenericFibreStatement.lean#L11-L12

import Mathlib
import Definitions.hex_c0.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsInGenericFibre
import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_62.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_WchartLePreimage
import Definitions.hex_59.hex_b5.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenOfFibreId
import Definitions.hex_47.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsInGenericFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.M0
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.generic_points_in_generic_fibre : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β), IsDomain O → (letI := β.toAlgebra; IsFractionRing O c.F) → genericPoints Y.X ⊆ Set.range Y.j := by sorry
