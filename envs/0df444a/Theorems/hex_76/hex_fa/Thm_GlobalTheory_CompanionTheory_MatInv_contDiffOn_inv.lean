-- Prove2me | Theorems.hex_76.hex_fa.Thm_GlobalTheory_CompanionTheory_MatInv_contDiffOn_inv
-- name    : GlobalTheory.CompanionTheory.MatInv.contDiffOn_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:16:22.529813+00:00
-- url     : https://prove2.me/theorems/76fad054-b7c8-543c-8703-d6d97ae0ac2f
-- title:
--   Mat Inv: cont Diff On inv
-- statement:
--   The Mat Inv construction uses the cont Diff On inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffOnChartInv.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffOnChartInv.lean#L39-L56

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.MatInv.contDiffOn_inv : ∀ {n : ℕ}, ContDiffOn ℝ ∞ (fun x : Mat n => x⁻¹) (GLs n) := by sorry
