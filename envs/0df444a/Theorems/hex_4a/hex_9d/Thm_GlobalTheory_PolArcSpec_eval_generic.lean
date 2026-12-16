-- Prove2me | Theorems.hex_4a.hex_9d.Thm_GlobalTheory_PolArcSpec_eval_generic
-- name    : GlobalTheory.PolArcSpec.eval_generic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:02:55.076486+00:00
-- url     : https://prove2.me/theorems/4a9d6776-2dd0-57eb-bb55-23d339299463
-- title:
--   Pol Arc Spec: eval generic
-- statement:
--   The Pol Arc Spec construction uses the eval generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArcBaseUniformizer.lean#L171-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArcBaseUniformizer.lean#L171-L234

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_47.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPAdicArcBase
import Definitions.hex_6f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowerSeriesArcAbelianLocus
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_37.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationData
import Definitions.hex_a9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AdmissibleBasePowerSeriesSpanX
import Definitions.hex_ee.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcFrame
import Definitions.hex_a9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcValuation
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_26.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsOpenImmersionJKPowerSeries
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_01.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointPullbackComparisonStatement
import Definitions.hex_d6.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcBaseUniformizer
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.PolArcSpec
open MonoidalCategory CartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem GlobalTheory.PolArcSpec.eval_generic (W : ValuationSubring ℂ) {O : Type} [CommRing O] {β : O →+* c.F} (Z : Model Xo c β)
    (Y : Model Xo c (c.V W).subtype) {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] [IsDiscreteValuationRing O']
    (b' : c.V W →+* O') (ϖ : O') (hϖ : Irreducible ϖ) (χ₀ : Sp (PowerSeries O') ⟶ Y.X)
    (hχ₀s : χ₀ ≫ Y.s = spMap (PowerSeries.C (R := O')) ≫ spMap b')
    (hχ₀ab : ∀ x : Sp (PowerSeries O'), χ₀ x ∈ abLocus Y.t.G ↔ PowerSeries.X ∉ x.asIdeal)
    (x₀ : Sp (FractionRing (PowerSeries O')) ⟶ Xo.XF c) (hx₀ : Out.jK (PowerSeries O') ≫ χ₀ = x₀ ≫ Y.j)
    (χ : Sp (PowerSeries O') ⟶ Z.X) (hχ : Out.jK (PowerSeries O') ≫ χ = x₀ ≫ Z.j)
    (ev : PowerSeries O' →+* O') (hevC : ∀ x, ev (PowerSeries.C x) = x) (hevX : ev PowerSeries.X = ϖ)
    (y₀ : Sp (FractionRing O') ⟶ Xo.XF c) (h0 : Out.jK O' ≫ spMap ev ≫ χ₀ = y₀ ≫ Y.j) :
    Out.jK O' ≫ spMap ev ≫ χ = y₀ ≫ Z.j := by sorry
