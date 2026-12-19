-- Prove2me | Theorems.hex_6c.hex_e3.Thm_GlobalTheory_CompanionTheory_VarLelong_varRadialWeight
-- name    : GlobalTheory.CompanionTheory.VarLelong.varRadialWeight
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:07:19.586644+00:00
-- url     : https://prove2.me/theorems/6ce3aba2-f9ee-5c99-a469-89bd6900c7d3
-- title:
--   Var Lelong: var Radial Weight
-- statement:
--   The Var Lelong construction uses the var Radial Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SheetIdentityAll.lean#L179-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SheetIdentityAll.lean#L179-L246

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

theorem GlobalTheory.CompanionTheory.VarLelong.varRadialWeight {d : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (d + 1)) (Fin n) ℂ}
    (x : Fin n → ℂ) (a : ℝ → ℝ) (t₀ T : ℝ)
    (hJ : J.IsPrime) (hd : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) = (d + 1 : ℕ))
    (hA : IsFiniteProjection J A) (ha : ContDiff ℝ ∞ a) (ht₀ : 0 < t₀)
    (hconst : ∀ t ∈ Set.Icc 0 t₀, a t = a 0) (hT : ∀ t, T ≤ t → a t = 0)
    (hint : (∫ τ in (0 : ℝ)..T, a τ * (((d + 1 : ℕ) : ℝ) * τ ^ (d + 1 - 1))) = 0) :
    ∫ y, chartDens J A (fun z => a (euclPot (z - x))) (fun _ => euclPot) y =
      ∫ y, chartDens J A (fun z => radialTransform (d + 1) a (euclPot (z - x))) (fun _ => logDistSq x) y := by sorry
