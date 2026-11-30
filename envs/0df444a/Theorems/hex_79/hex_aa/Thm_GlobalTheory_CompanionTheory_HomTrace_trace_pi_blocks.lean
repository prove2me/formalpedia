-- Prove2me | Theorems.hex_79.hex_aa.Thm_GlobalTheory_CompanionTheory_HomTrace_trace_pi_blocks
-- name    : GlobalTheory.CompanionTheory.HomTrace.trace_pi_blocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:08:07.290157+00:00
-- url     : https://prove2.me/theorems/79aaa9c2-a5a5-5001-8388-090c6993a452
-- title:
--   Hom Trace: trace pi blocks
-- statement:
--   The Hom Trace construction uses the trace pi blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceFactorTensorDecomp.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceFactorTensorDecomp.lean#L11-L32

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_dc.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalOfHom
import Definitions.hex_ed.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceFactorTensorDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HomTrace

theorem GlobalTheory.CompanionTheory.HomTrace.trace_pi_blocks {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Type)
    [∀ i, AddCommGroup (P i)] [∀ i, Module ℂ (P i)] [∀ i, FiniteDimensional ℂ (P i)]
    (S : ∀ i, P i →ₗ[ℂ] P i) :
    LinearMap.trace ℂ (∀ i, P i) (LinearMap.pi fun i => S i ∘ₗ LinearMap.proj i) =
      ∑ i, LinearMap.trace ℂ (P i) (S i) := by sorry
