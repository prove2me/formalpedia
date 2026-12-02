-- Prove2me | Theorems.hex_4e.hex_bf.Thm_LevelTowerAlt_levi_chartFun_gen
-- name    : LevelTowerAlt.levi_chartFun_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:43:20.38815+00:00
-- url     : https://prove2.me/theorems/4ebf9ca5-2c57-5c1c-940d-c0d55ea0e72d
-- title:
--   Level Tower Alt: levi chart Fun gen
-- statement:
--   The Level Tower Alt construction uses the levi chart Fun gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TiedRegularizationAsymptotic.lean#L28-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TiedRegularizationAsymptotic.lean#L28-L121

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_89.hex_a2.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtSmoothOnProj
import Definitions.hex_83.hex_88.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtLogH
import Definitions.hex_e8.hex_d8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TiedRegularizationAsymptotic
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts contDiffAt_comp_symm_of_smoothOn)
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W) (M : XModel D)

theorem LevelTowerAlt.levi_chartFun_gen (P : PotentialCharts M.atlas) (ref : HermLine J) (hth : ThRef M ref P.th)
    {φ : M.Xc → ℝ} (hφ : M.atlas.Smooth φ) {g : (Fin D.n → ℂ) → (Σ k, J k) → ℂ} {t : Fin D.n → ℂ}
    (hg : AnalyticAt ℂ g t) (hm : ∀ᶠ s in 𝓝 t, g s ∈ mcPts (mCoordIdeal D.y)) (k : Fin P.N)
    (hk : M.proj (g t) ∈ (P.chart k).source) (v : Fin D.n → ℂ) :
    levi (fun s => Real.log (ref.h (g s)) + φ (M.proj (g s))) t v =
      levi (P.chartFun φ k) (P.chart k (M.proj (g t))) (fderiv ℂ (fun s => P.chart k (M.proj (g s))) t v) := by sorry
