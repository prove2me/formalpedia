-- Prove2me | Theorems.hex_ba.hex_83.Thm_GlobalTheory_CompanionTheory_GelFlagPf_mem_iff_repr
-- name    : GlobalTheory.CompanionTheory.GelFlagPf.mem_iff_repr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:00:15.225157+00:00
-- url     : https://prove2.me/theorems/ba839f04-2f9e-51bf-ab73-aae0efc5835f
-- title:
--   Gel Flag Pf: mem iff repr
-- statement:
--   The Gel Flag Pf construction uses the mem iff repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffMulRight.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffMulRight.lean#L20-L31

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_30.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommuteStatement
import Definitions.hex_8b.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormalStatement
import Definitions.hex_8e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelFlagPf
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.GelFlagPf.mem_iff_repr {ι E : Type*} [AddCommGroup E] [Module ℂ E] (b : Module.Basis ι ℂ E) (T : Set ι)
    (W : Submodule ℂ E) (hW : W = Submodule.span ℂ (b '' T)) (v : E) :
    v ∈ W ↔ ∀ a, a ∉ T → b.repr v a = 0 := by sorry
