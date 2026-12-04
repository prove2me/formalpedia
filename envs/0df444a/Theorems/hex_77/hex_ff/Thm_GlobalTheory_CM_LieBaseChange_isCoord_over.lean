-- Prove2me | Theorems.hex_77.hex_ff.Thm_GlobalTheory_CM_LieBaseChange_isCoord_over
-- name    : GlobalTheory.CM.LieBaseChange.isCoord_over
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:16:56.945445+00:00
-- url     : https://prove2.me/theorems/77fffbb1-ffe9-555a-9e06-a206e8e3aaa7
-- title:
--   Lie Base Change: is Coord over
-- statement:
--   The Lie Base Change construction uses the is Coord over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/DegreeLieLatticesCmTripleBaseChange.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/DegreeLieLatticesCmTripleBaseChange.lean#L47-L58

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinatesStatement
import Definitions.hex_5c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescriptionStatement
import Definitions.hex_35.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebraStatement
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegersStatement
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLatticesStatement
import Definitions.hex_3e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegLatticeNumberFieldExtensionEqStatement
import Definitions.hex_65.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EigenLatticeNumberFieldBaseChangeStatement
import Definitions.hex_68.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegreeLieLatticeHermitianInvariantStatement
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegreeLieLatticesCmTripleBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieBaseChange
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {j : K →+* K'}
variable {P : Out.PolAV (Sp (𝓞 K))} {P' : Out.PolAV (Sp (𝓞 K'))} {ξ : P'.A.left ⟶ P.A.left} {F : GenFib P}
  {Q : Out.PolAV (Sp K')} {hd : SmoothOfRelativeDimension F.P₀.g Q.A.hom} {φ' : Q.A.left ⟶ P'.A.left}
  {fib : IsPolFibre (algebraMap (𝓞 K') K') P' (withDim Q F.P₀.g hd) φ'} {v' : Fin F.P₀.g → (epsR K' ⟶ Q.A)}
  {basis : IsLieBasis v'} {ψ : Q.A.left ⟶ F.P₀.A.left}
local notation "F₁" => (GenFib.mk (withDim Q (Out.PolAV.g (GenFib.P₀ F)) hd) φ' fib v' basis : GenFib P')

theorem GlobalTheory.CM.LieBaseChange.isCoord_over (hξ : IsGrpPullback P'.A P.A (spMap (RingOfIntegers.mapRingHom j)) ξ)
    (hψ : IsGrpPullback Q.A F.P₀.A (spMap j) ψ) (w : ψ ≫ F.φ = φ' ≫ ξ) (hv : ∀ i, IsVecOver j ψ (F.v i) (v' i))
    {u : epsR (𝓞 K) ⟶ P.A} {c : Fin F.P₀.g → K} (hc : F.IsCoord u c) {u' : epsR (𝓞 K') ⟶ P'.A}
    (hu : IsVecOver (RingOfIntegers.mapRingHom j) ξ u u') : (F₁).IsCoord u' (fun i => j (c i)) := by sorry
