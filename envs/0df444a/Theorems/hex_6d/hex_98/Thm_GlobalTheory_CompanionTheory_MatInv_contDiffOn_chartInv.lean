-- Prove2me | Theorems.hex_6d.hex_98.Thm_GlobalTheory_CompanionTheory_MatInv_contDiffOn_chartInv
-- name    : GlobalTheory.CompanionTheory.MatInv.contDiffOn_chartInv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:04:38.473466+00:00
-- url     : https://prove2.me/theorems/6d984304-9d9c-59a5-9236-ee87d36b3f2b
-- title:
--   Mat Inv: cont Diff On chart Inv
-- statement:
--   The Mat Inv construction uses the cont Diff On chart Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffOnChartInv.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffOnChartInv.lean#L23-L33

import Mathlib
import Definitions.hex_d4.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_EquivariantCalculus_ImportsAlt
import Definitions.hex_ff.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnChartInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Calc2 PositivityTheory.RgBcC.Calc2.L
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatInv
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Matrix.linftyOpNormedSpace

theorem GlobalTheory.CompanionTheory.MatInv.contDiffOn_chartInv (n : ℕ) :
    ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℂ => (chart n).symm (Ring.inverse (chart n M)))
      {M | IsUnit (chart n M)} := by sorry
