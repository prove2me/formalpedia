-- Prove2me | Theorems.hex_91.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_regNbarQ_smooth_eq_d0904242f050
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_regNbarQ_smooth_eq_d0904242f050
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:36:36.545604+00:00
-- url     : https://prove2.me/theorems/911d8de8-c361-5cb5-9861-d412b9cbddb7
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Nbar Levi Chart Reg reg Nbar Q smooth eq d0904242f050: P2 M Ground Theory Heights  Heights Nine Statements Nbar Levi Chart Reg reg Nbar Q smooth eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Nbar Levi Chart Reg reg Nbar Q smooth eq d0904242f050 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Nbar Levi Chart Reg reg Nbar Q smooth eq d0904242f050 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNbarLeviChartReg.lean#L61-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNbarLeviChartReg.lean#L61-L120

import Mathlib
import Definitions.hex_5f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StRefChartDisc
import Definitions.hex_72.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StConeTangentDisc
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_68.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_RegularizedCurvature
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm (levi levi_comp levi_add_smul levi_re_analytic levi_congr)
open GroundTheory.Heights₂.Heights.NineStatements.NbarLeviChartReg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
open MuRegSmooth TopNPoly NbarSmooth

theorem P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_regNbarQ_smooth_eq_d0904242f050 [DecidableEq Ψ] (hE : HermExtend.Statement) (hP : ProjSmoothAlong.Statement)
    (D : ComponentData II Ψ K ι Ω E) (H : HodgeData D) (M : XModel D) (S : LogLogRegularisationSetting M D.Xo (muLine H))
    (B p q : ℕ) (t : ℝ) (hsm : M.atlas.Smooth (S.regWeight t)) :
    IsSmoothHerm (regNbarQ H M S B p q t) ∧ ∀ z ∈ mcPts (mCoordIdeal D.y),
      (regNbarQ H M S B p q t).h z = (S.ref.h z * Real.exp (S.regWeight t (M.proj z))) ^ q *
        (∏ p' ∈ D.SB B, D.vertFactor p' z) ^ q * D.A'.h z ^ p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«NbarLeviChartReg».«regNbarQ_smooth_eq» := P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_regNbarQ_smooth_eq_d0904242f050
