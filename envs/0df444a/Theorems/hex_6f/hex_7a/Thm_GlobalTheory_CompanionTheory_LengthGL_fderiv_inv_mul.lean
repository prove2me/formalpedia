-- Prove2me | Theorems.hex_6f.hex_7a.Thm_GlobalTheory_CompanionTheory_LengthGL_fderiv_inv_mul
-- name    : GlobalTheory.CompanionTheory.LengthGL.fderiv_inv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:54:55.495602+00:00
-- url     : https://prove2.me/theorems/6f7a35ff-34cb-5efb-aea5-c69f26204638
-- title:
--   Length GL: fderiv inv mul
-- statement:
--   The Length GL construction uses the fderiv inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFunctionFactsHold.lean#L171-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFunctionFactsHold.lean#L171-L197

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LengthGL
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LengthGL.fderiv_inv_mul {x : Mat n} (hx : x ∈ GLs n) (v : Mat n) :
    fderiv ℝ (fun y : Mat n => y⁻¹) x (x * v) = -(v * x⁻¹) := by sorry
