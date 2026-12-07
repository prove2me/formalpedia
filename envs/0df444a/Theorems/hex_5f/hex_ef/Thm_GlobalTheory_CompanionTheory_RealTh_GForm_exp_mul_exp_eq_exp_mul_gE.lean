-- Prove2me | Theorems.hex_5f.hex_ef.Thm_GlobalTheory_CompanionTheory_RealTh_GForm_exp_mul_exp_eq_exp_mul_gE
-- name    : GlobalTheory.CompanionTheory.RealTh.GForm.exp_mul_exp_eq_exp_mul_gE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:52.311532+00:00
-- url     : https://prove2.me/theorems/5fef097d-cf7d-530d-96b7-aaf1d480bbdf
-- title:
--   GForm: exp mul exp eq exp mul g E
-- statement:
--   The GForm construction uses the exp mul exp eq exp mul g E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealThetaKernelFormula.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealThetaKernelFormula.lean#L30-L42

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
import Definitions.hex_38.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealThetaKernelFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTh GlobalTheory.CompanionTheory.RealTh.GForm

theorem GlobalTheory.CompanionTheory.RealTh.GForm.exp_mul_exp_eq_exp_mul_gE (a d c r ρ : ℝ) (hc : c ≠ 0) (v : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I *
        (((a * ρ ^ 2 + d * Complex.normSq v - 2 * (ρ * v.re)) / c : ℝ) : ℂ)) *
      Complex.exp (-2 * Real.pi * ((Complex.normSq (v * r) : ℝ) : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (ρ : ℂ) ^ 2 / c)) *
      gE (gA c d r) (Complex.I * ((-(2 * Real.pi * ρ) / c : ℝ) : ℂ)) v := by sorry
