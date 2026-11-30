-- Prove2me | Theorems.hex_77.hex_af.Thm_GlobalTheory_taylorPoly_iteratedFDeriv_le
-- name    : GlobalTheory.taylorPoly_iteratedFDeriv_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:32.390905+00:00
-- url     : https://prove2.me/theorems/77af12fe-1a5b-4ea1-9d4d-2d056b9141d6
-- title:
--   Global Theory: taylor Poly iterated FDeriv le
-- statement:
--   The Global Theory construction uses the taylor Poly iterated FDeriv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTaylorPartialSumDerivBound.lean#L31-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTaylorPartialSumDerivBound.lean#L31-L112

import Mathlib
import Definitions.hex_ef.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorPartialSumDerivBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
open GlobalTheory

theorem GlobalTheory.taylorPoly_iteratedFDeriv_le : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ψ : SchwartzMap V ℂ) (A ρ : ℝ), (∀ (j : ℕ) (y : V), ‖iteratedFDeriv ℝ j ψ y‖ ≤ A * ρ ^ j) →
    ∀ (m a : ℕ) (x : V), ‖iteratedFDeriv ℝ a (fun y => ∑ j ∈ Finset.range (m + 1),
      ((j ! : ℝ))⁻¹ • iteratedFDeriv ℝ j ψ 0 (fun _ => y)) x‖ ≤ |A| * |ρ| ^ a * Real.exp (|ρ| * ‖x‖) := by sorry
