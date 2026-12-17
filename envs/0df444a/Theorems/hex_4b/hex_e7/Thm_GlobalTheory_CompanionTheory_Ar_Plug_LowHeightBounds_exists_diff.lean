-- Prove2me | Theorems.hex_4b.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Plug_LowHeightBounds_exists_diff
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.LowHeightBounds.exists_diff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:17:20.861098+00:00
-- url     : https://prove2.me/theorems/4be7c134-aeab-5415-946a-2ea21e66178d
-- title:
--   Low Height Bounds: exists diff
-- statement:
--   The Low Height Bounds construction uses the exists diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsBLieEqSmul.lean#L344-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsBLieEqSmul.lean#L344-L378

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_6f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundStatementHolds
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapToModel
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Definitions.hex_6b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentEvLieOfLieTie
import Definitions.hex_bf.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlCSurjectiveAndLinearIndependentBLie
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieTieOfFrMap
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestValueEqConstMulReadingSecZ
import Definitions.hex_b0.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_RamifiedEigenLiftsGeneral
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_c9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHTFrameCpAndNonempty
import Definitions.hex_f1.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBLieEqSmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_8e.hex_0f.Thm_GlobalTheory_EquivDesc_exists_diff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.LowHeightBounds
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C]
  [Algebra c.F C] [StarRing (𝓞 E)]

theorem GlobalTheory.CompanionTheory.Ar.Plug.LowHeightBounds.exists_diff [IsGalois ℚ E] {T : CDVR} {io : c.F →+* T.Fr} {la : HeightOneSpectrum (𝓞 c.F)} {e : ℕ}
    (ho : OverLa la T.V io e) (hpl : (p : 𝓞 c.F) ∈ la.asIdeal) (hv : v.Integers O) (k : T.Fr →+* C)
    (kO : T.V →+* O) (hk : ∀ a, algebraMap O C (kO a) = k (algebraMap T.V T.Fr a))
    (hkc : ∀ x, k (io x) = algebraMap c.F C x) (τ : E →+* ℂ) :
    ∃ δ ∈ differentIdeal ℤ (𝓞 E), δ ≠ 0 ∧ Real.log (v (embAt c C τ (δ : E))) * (Module.finrank ℚ E : ℝ) =
      (padicValNat p (discr E).natAbs : ℝ) * Real.log (v (p : C)) := by sorry
