-- Prove2me | Theorems.hex_76.hex_89.Thm_GlobalTheory_ClsVal_Reach_exists_lift_of_reached
-- name    : GlobalTheory.ClsVal.Reach.exists_lift_of_reached
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:32:49.029741+00:00
-- url     : https://prove2.me/theorems/768929e6-6bd8-58e0-80e5-c1115212ba13
-- title:
--   Reach: exists lift of reached
-- statement:
--   The Reach construction uses the exists lift of reached property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RdUEqConstMulClsSum.lean#L85-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RdUEqConstMulClsSum.lean#L85-L185

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinear
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeight
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_05.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConstOfNormFactorUnitFr
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FgOfSmulLe
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Definitions.hex_1e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreUnitFrameUniformisation
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProdLevelOneThetaEqVacuumTheta
import Definitions.hex_e2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftMarked
import Definitions.hex_e3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InjectiveOfKerCountable
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ClassSumEvalComplexPointEqClassicalStatement
import Definitions.hex_14.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RdUEqConstMulClsSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_fb.hex_d2.Thm_GlobalTheory_LevelCoverCompare_evR_fnRule
import Theorems.hex_11.hex_a6.Thm_GlobalTheory_LevelCoverCompare_fnAt_comp
import Theorems.hex_04.hex_68.Thm_GlobalTheory_LevelCoverCompare_fnRule_mem
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.ClsVal GlobalTheory.ClsVal.Reach
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.IndefiniteRowSideFullHecke.DeltaDatumCombinedCoefficient (fnAt basePt)
open GlobalTheory.LevelCoverCompare (fnRule evR_fnRule fnRule_mem fnAt_comp)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Geo.Tor.Level H}

theorem GlobalTheory.ClsVal.Reach.exists_lift_of_reached {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n) [Algebra c.F ℂ]
    [Algebra d.c₂.F ℂ] (hk : ∀ t : c.F, algebraMap d.c₂.F ℂ (d.eF t) = algebraMap c.F ℂ t)
    (hσ : GoodEmb d.c₂ (algebraMap d.c₂.F ℂ)) (hlev : d.IsLev) (hA : l.A = 1) (hA₂ : d.l₂.A = 1) {r g : ℕ} (hr : 1 ≤ r)
    {X : Data E r} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {e : Fin g ≃ Lt1 Dw}
    {x : Frame X.Ψ r} {L : Lt E r} {y : FrPt Xo c ℂ} (A : AnFib X bas idx e x L y) (hsym : IsSympl X bas)
    (hx : x ∈ X.dom) (hL : SelfD X L) {mk mk₂ : Dw.La →ₗ[𝓞 E] (Fin r → E)} (hm : IsMark l L mk) (hmk : A.Marked mk)
    (hm₂ : IsMark d.l₂ L mk₂) (ho₂ : MarkOver l d.l₂ L mk mk₂) {x₀ : Frame X.Ψ r} (hx₀ : x₀ ∈ X.dom) {y₀ : FrPt Xo c ℂ}
    {z₀ : FrPt d.Xo₂ d.c₂ ℂ} (A₀ : AnFib X bas idx e x₀ L z₀) (h₀ : FrOver d z₀ y₀) (hA₀ : A₀.Marked mk₂) :
    ∃ (y₂ : FrPt d.Xo₂ d.c₂ ℂ) (A₂ : AnFib X bas idx e x L y₂), FrOver d y₂ y ∧ A₂.Marked mk₂ ∧
      ∀ θ, A.Reads 1 y.s θ → A₂.Reads 1 y₂.s θ := by sorry
