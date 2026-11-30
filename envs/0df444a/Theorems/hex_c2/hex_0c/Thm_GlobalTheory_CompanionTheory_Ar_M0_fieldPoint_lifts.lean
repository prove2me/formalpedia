-- Prove2me | Theorems.hex_c2.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_M0_fieldPoint_lifts
-- name    : GlobalTheory.CompanionTheory.Ar.M0.fieldPoint_lifts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:30:46.459171+00:00
-- url     : https://prove2.me/theorems/c20c1181-cffa-5f39-8c99-89b5630fafc4
-- title:
--   M0: field Point lifts
-- statement:
--   The M0 construction uses the field Point lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FieldPointLiftsGenericFibre.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FieldPointLiftsGenericFibre.lean#L12-L13

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_62.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_WchartLePreimage
import Definitions.hex_59.hex_b5.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenOfFibreId
import Definitions.hex_7d.hex_dc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MlLift
import Definitions.hex_cc.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FieldPointLiftsGenericFibre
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.M0

theorem GlobalTheory.CompanionTheory.Ar.M0.fieldPoint_lifts : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β), (letI := β.toAlgebra; IsFractionRing O c.F) → ∀ (K : Type) [Field K] (x : Sp K ⟶ Y.X), Set.range x ⊆ Set.range Y.j → ∃ y : Sp K ⟶ Xo.XF c, y ≫ Y.j = x := by sorry
