-- Prove2me | Theorems.hex_bf.hex_8c.Thm_GlobalTheory_PointSig_hasSigFrames_of_rTau
-- name    : GlobalTheory.PointSig.hasSigFrames_of_rTau
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:40:50.945491+00:00
-- url     : https://prove2.me/theorems/bf8cfca9-4913-582e-b424-f938be64cab1
-- title:
--   Point Sig: has Sig Frames of r Tau
-- statement:
--   The Point Sig construction uses the has Sig Frames of r Tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSigFramesPatPoint.lean#L264-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSigFramesPatPoint.lean#L264-L278

import Mathlib
import Definitions.hex_8e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairTAdjTLeft
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFinrankOfCokernel
import Definitions.hex_1a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasis
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PlaceShiftSt
import Definitions.hex_15.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsUnivRingBc
import Definitions.hex_4a.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankPf
import Definitions.hex_82.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_UnivChartLoc
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesPatPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.PointMap
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PointSig
open GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} {O : Type}
  [CommRing O] [Algebra O C] [Fact ¬IsUnit (ℓ : O)] [IsAdicComplete (Ideal.span {(ℓ : O)}) O] [Algebra ℤ_[ℓ] O]
  [Algebra ℤ_[ℓ] C] [IsScalarTower ℤ_[ℓ] O C]
open Classical

theorem GlobalTheory.PointSig.hasSigFrames_of_rTau [StarRing (𝓞 E)] (P : Point ℓ v O (𝓞 E)) (hcok : CokernelBound P)
    (hW : P.W = Submodule.span C (Set.range P.bLie)) (rt : 𝓞 E) (τ : E →+* C) (hrt : τ ((star rt : 𝓞 E) : E) ≠ τ (rt : E))
    {p q : ℕ} (h : ∀ χ : 𝓞 E →+* O, AvDefs.rTau P.Gt P.oGt χ = if algebraMap O C (χ rt) = τ (rt : E) then p else q) :
    HasSigFrames P rt τ p q := by sorry
