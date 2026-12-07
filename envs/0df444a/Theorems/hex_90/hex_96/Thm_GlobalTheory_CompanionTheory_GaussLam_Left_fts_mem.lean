-- Prove2me | Theorems.hex_90.hex_96.Thm_GlobalTheory_CompanionTheory_GaussLam_Left_fts_mem
-- name    : GlobalTheory.CompanionTheory.GaussLam.Left.fts_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:28:54.325263+00:00
-- url     : https://prove2.me/theorems/9096c8c8-1950-581c-a075-16856874cc7d
-- title:
--   Left: fts mem
-- statement:
--   The Left construction uses the fts mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantSquare.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantSquare.lean#L42-L47

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_a4.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.Left
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]

theorem GlobalTheory.CompanionTheory.GaussLam.Left.fts_mem [MeasurableSpace E] [BorelSpace E] {ψ : AddChar E Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    (μ : Measure E) [μ.IsAddHaarMeasure] (σ : E ≃ₐ[F] E) {Φ : E → ℂ} (hΦ : Φ ∈ schwartzBruhat E) :
    (fun u => localFourier μ ψ Φ (σ u)) ∈ schwartzBruhat E := by sorry
