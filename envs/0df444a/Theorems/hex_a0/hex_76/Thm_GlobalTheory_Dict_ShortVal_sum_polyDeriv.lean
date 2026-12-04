-- Prove2me | Theorems.hex_a0.hex_76.Thm_GlobalTheory_Dict_ShortVal_sum_polyDeriv
-- name    : GlobalTheory.Dict.ShortVal.sum_polyDeriv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:34:57.139558+00:00
-- url     : https://prove2.me/theorems/a07665c5-d363-59ac-9caf-8f335f4ff886
-- title:
--   Short Val: sum poly Deriv
-- statement:
--   The Short Val construction uses the sum poly Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ShortThetaValueComplexPointEqClassicalTheta.lean#L143-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ShortThetaValueComplexPointEqClassicalTheta.lean#L143-L171

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObject
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLaws
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinear
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeight
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockHxDifferentiable
import Definitions.hex_4d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SectionsReadAsTranslatesAtScaledPointStatement
import Definitions.hex_7d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HarmonicConnectionValueEqPolynomialDerivativeStatement
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsEvenRepsTensorLatticeAndSumStatement
import Definitions.hex_a4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreIsotropicPointsInjectiveRootsStatement
import Definitions.hex_09.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ShortThetaValueComplexPointEqClassicalTheta
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ShortVal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}
variable {X : Data E r} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)

theorem GlobalTheory.Dict.ShortVal.sum_polyDeriv (hs : IsSympl X bas) (hn : Even n) {x : Frame X.Ψ r} (hx : x ∈ X.dom) {σ Q J : Type}
    [Fintype Q] [Fintype J] {P : MvPolynomial σ ℂ} {d : ℕ} (hP : P.IsHomogeneous d) (D : σ → Fin n → Fin g → ℂ)
    (w : Q → ℂ) (Y : Q → Matrix (Fin n) (Fin r) E) (u : J → Matrix (Fin n) (Fin r) E) {v p : TF n g}
    (hv : IsSB v) (hp : IsSB p) {t : ℂ} (h : ∑ i, heisG X bas (u i) v = t • p) (κ N : ℂ) :
    ∑ q, w q * ∑ i, I2.polyDeriv P D
        (fun z => κ * thA X bas idx (heisG X bas (Y q) (heisG X bas (u i) v)) x (N • z)) 0 =
      N ^ d * t * κ * I2.polyDeriv P D (thA X bas idx (∑ q, w q • heisG X bas (Y q) p) x) 0 := by sorry
