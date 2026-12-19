-- Prove2me | Theorems.hex_6f.hex_01.Thm_GlobalTheory_CompanionTheory_VarLelong_maDens_log_all
-- name    : GlobalTheory.CompanionTheory.VarLelong.maDens_log_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T02:08:43.552643+00:00
-- url     : https://prove2.me/theorems/6f015ea9-e0ec-5b67-9ba5-8d2f14cb1da9
-- title:
--   Var Lelong: ma Dens log all
-- statement:
--   The Var Lelong construction uses the ma Dens log all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SheetIdentityAll.lean#L57-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SheetIdentityAll.lean#L57-L85

import Mathlib
import Definitions.hex_1d.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LocalFiniteness_FieldNumbersSemilocalMaxIdeals
import Definitions.hex_a6.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegMassNearSmall
import Definitions.hex_83.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegBallMass
import Definitions.hex_df.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegFormCompare
import Definitions.hex_cd.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegLelongMono
import Definitions.hex_f3.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegLelongAnnulus
import Definitions.hex_3e.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegRadialWeight
import Definitions.hex_3f.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRadialPrimitive
import Definitions.hex_5e.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLogPow
import Definitions.hex_41.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegLogDensNonneg
import Definitions.hex_f6.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSmallSetBallCover
import Definitions.hex_db.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSmallSetTubeVolume
import Definitions.hex_ff.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPrimeTubeVolume
import Definitions.hex_4a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarietyMassLower
import Definitions.hex_3f.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTangentGraphLowerDensity
import Definitions.hex_16.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarietyTangentGraphDense
import Definitions.hex_62.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarietyLelongMono
import Definitions.hex_70.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarWirtinger
import Definitions.hex_19.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarLelongMono
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_9b.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheetIdentityAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VarLelong
open GroundTheory.Heights₂.Heights MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.VarLelong.maDens_log_all {e : ℕ} (p : (Fin (e + 1) → ℂ) → ℝ) (y : Fin (e + 1) → ℂ)
    (hp : ContDiffAt ℝ 2 p y) (hpos : 0 < p y) :
    maDens (fun _ : Fin (e + 1) => Real.log ∘ p) y =
      maDens (fun _ : Fin (e + 1) => p) y / p y ^ (e + 1) -
        ((e + 1 : ℕ) : ℝ) * gradDens (fun _ : Fin e => p) p p y / p y ^ (e + 2) := by sorry
