-- Prove2me | Theorems.hex_4f.hex_0a.Thm_GlobalTheory_T_centralizer_bounded_valuation_kernel
-- name    : GlobalTheory.T.centralizer_bounded_valuation_kernel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:53:01.037403+00:00
-- url     : https://prove2.me/theorems/4f0ab186-f65e-5ca9-aec7-7f84b76e44a9
-- title:
--   T: centralizer bounded valuation kernel
-- statement:
--   The T construction uses the centralizer bounded valuation kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerBoundedValuationKernelStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerBoundedValuationKernelStatement.lean#L7-L12

import Mathlib
import Definitions.hex_75.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerBoundedValuationKernel
import Mathlib
import Definitions.hex_8e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerBoundedValuationKernelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.centralizer_bounded_valuation_kernel : ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] L →
    ∀ (n : ℕ) (N : GL (Fin n) L), N.val.charpoly.Separable →
    ∃ (v : Subgroup.centralizer {N} →* Multiplicative (Fin n → ℤ)) (c : ℝ),
      ∀ z : Subgroup.centralizer {N}, v z = 1 → ∀ i j,
        ‖((((z : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j : L) : PadicAlgCl p)‖ ≤ c := by sorry
