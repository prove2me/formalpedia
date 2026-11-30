-- Prove2me | Theorems.hex_64.hex_92.Thm_GlobalTheory_CompanionTheory_GelFlagPf_exists_nil
-- name    : GlobalTheory.CompanionTheory.GelFlagPf.exists_nil
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:00:15.402658+00:00
-- url     : https://prove2.me/theorems/649236b2-e335-5000-9dab-92487ea5ba12
-- title:
--   Gel Flag Pf: exists nil
-- statement:
--   The Gel Flag Pf construction uses the exists nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffMulRight.lean#L157-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffMulRight.lean#L157-L207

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

theorem GlobalTheory.CompanionTheory.GelFlagPf.exists_nil {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} {blk : Fin n → ℕ} {P : Mat n} (hP : IsUnit P)
    (hb : ∀ a, blk a ≤ 2) (h1 : ∀ v, v ∈ W₁ ↔ ∀ a, 0 < blk a → (P⁻¹ *ᵥ v) a = 0)
    (h2 : ∀ v, v ∈ W₂ ↔ ∀ a, 1 < blk a → (P⁻¹ *ᵥ v) a = 0) {u : Mat n}
    (hu : ∀ a b, ¬ blk a < blk b → (u - 1) a b = 0) :
    ∃ U ∈ nilSet W₁ W₂, U.val = P * u * P⁻¹ := by sorry
