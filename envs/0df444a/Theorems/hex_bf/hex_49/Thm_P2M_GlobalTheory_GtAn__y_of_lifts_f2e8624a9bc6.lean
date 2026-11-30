-- Prove2me | Theorems.hex_bf.hex_49.Thm_P2M_GlobalTheory_GtAn__y_of_lifts_f2e8624a9bc6
-- name    : P2M_GlobalTheory_GtAn__y_of_lifts_f2e8624a9bc6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:32:42.422022+00:00
-- url     : https://prove2.me/theorems/bf49f24c-5b44-5a3f-b6b6-d104d55582dd
-- title:
--   P2 M Global Theory Gt An  y of lifts f2e8624a9bc6: P2 M Global Theory Gt An  y of lifts f2e8624a9bc6
-- statement:
--   The P2 M Global Theory Gt An  y of lifts f2e8624a9bc6 construction uses the P2 M Global Theory Gt An  y of lifts f2e8624a9bc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/NonemptyGtAnOfToric.lean#L212-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/NonemptyGtAnOfToric.lean#L212-L224

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CardLeOfLinearIndependentTheta
import Definitions.hex_ca.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyGtAnOfToric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
open GlobalTheory.GtAn₀
variable {b : O →+* ℂ} {a : ArcIn D l β ℂ b} (Λ : GtAn₀ a)

theorem P2M_GlobalTheory_GtAn__y_of_lifts_f2e8624a9bc6 {k : ℕ} [NeZero k] (p : Out.QkPt a.D₀ (FractionRing ℂ) k) : letI := H.starRing
    ∀ la : Λ.A.La, Λ.Lifts p la → ∃ z, p.y = Λ.y la + k • z := by sorry

alias «GlobalTheory».«GtAn₀».«y_of_lifts» := P2M_GlobalTheory_GtAn__y_of_lifts_f2e8624a9bc6
