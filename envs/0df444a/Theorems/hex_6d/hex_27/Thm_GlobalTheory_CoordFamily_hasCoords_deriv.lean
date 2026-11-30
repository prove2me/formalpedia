-- Prove2me | Theorems.hex_6d.hex_27.Thm_GlobalTheory_CoordFamily_hasCoords_deriv
-- name    : GlobalTheory.CoordFamily.hasCoords_deriv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:34:58.311354+00:00
-- url     : https://prove2.me/theorems/6d27b73d-88be-5a2c-8436-026fa43b56cf
-- title:
--   Coord Family: has Coords deriv
-- statement:
--   The Coord Family construction uses the has Coords deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CoordsDetermineFamily.lean#L58-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CoordsDetermineFamily.lean#L58-L77

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Definitions.hex_3b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CoordsDetermineFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.CoordFamily
open Filter Topology GlobalTheory.Specialise GlobalTheory.AmpleSpan GlobalTheory.HolHom
variable {X Y : Scheme.{0}} {f : X ⟶ Y} {H : LB X} {I : Type} {t : I → LB.Sec H}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {x : V → (Sp ℂ ⟶ X)} {cf : I → V → ℂ}

theorem GlobalTheory.CoordFamily.hasCoords_deriv (hcov : ⨆ l, Out.nonzeroLocus (t l) = ⊤) (hc : ∀ v, HasCoords (x v) t fun i => cf i v)
    {z w : V} (hx : HolAt x z) (hd : ∀ i, DifferentiableAt ℂ (cf i) z) {ν : Sp (DualNumber ℂ) ⟶ X}
    (hν : IsDerivAt x z w ν) :
    HasCoords ν t fun i => TrivSqZeroExt.inl (cf i z) + TrivSqZeroExt.inr (fderiv ℂ (cf i) z w) := by sorry
