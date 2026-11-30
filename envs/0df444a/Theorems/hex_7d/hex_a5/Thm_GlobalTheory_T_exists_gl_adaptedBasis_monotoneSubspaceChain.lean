-- Prove2me | Theorems.hex_7d.hex_a5.Thm_GlobalTheory_T_exists_gl_adaptedBasis_monotoneSubspaceChain
-- name    : GlobalTheory.T.exists_gl_adaptedBasis_monotoneSubspaceChain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:35.034546+00:00
-- url     : https://prove2.me/theorems/7da57a81-595b-59e8-94a5-ba9ae327e412
-- title:
--   T: exists gl adapted Basis monotone Subspace Chain
-- statement:
--   The T construction uses the exists gl adapted Basis monotone Subspace Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlAdaptedBasisMonotoneSubspaceChainStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlAdaptedBasisMonotoneSubspaceChainStatement.lean#L8-L12

import Mathlib
import Definitions.hex_b5.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlAdaptedBasisMonotoneSubspaceChain
import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_f0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlAdaptedBasisMonotoneSubspaceChainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_gl_adaptedBasis_monotoneSubspaceChain : ∀ {K : Type} [Field K] {n m : ℕ} (Y : Fin (m + 1) → Submodule K (Fin n → K)), Monotone Y → Y 0 = ⊥ → Y (Fin.last m) = ⊤ →
    ∃ (d : Fin m → ℕ) (h : ∑ j, d j = n) (g : GL (Fin n) K), ∀ (j : Fin (m + 1)) (y : Fin n → K),
      y ∈ Y j ↔ ∀ i : Fin n, (j : ℕ) ≤ ((GlobalTheory.SmGL.blk (GlobalTheory.SmGL.stdBlocks d h) i : Fin m) : ℕ) →
        (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ y) i = 0 := by sorry
