-- Prove2me | Theorems.hex_93.hex_f2.Thm_GlobalTheory_T_sobolev_embedding_discrete_series_hilbertSchmidt
-- name    : GlobalTheory.T.sobolev_embedding_discrete_series_hilbertSchmidt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:10:36.815629+00:00
-- url     : https://prove2.me/theorems/93f2825e-1d36-5ba3-81c4-3ef2900ff8fb
-- title:
--   T: sobolev embedding discrete series hilbert Schmidt
-- statement:
--   The T construction uses the sobolev embedding discrete series hilbert Schmidt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SobolevEmbeddingDiscreteSeriesHilbertSchmidtStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SobolevEmbeddingDiscreteSeriesHilbertSchmidtStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevEmbeddingDiscreteSeriesHilbertSchmidt
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_50.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevEmbeddingDiscreteSeriesHilbertSchmidtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sobolev_embedding_discrete_series_hilbertSchmidt : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mx n → (H →L[ℂ] H)), Std ε σ → ∃ (S : List (List (Mx n))) (C : ℝ), Words (lieSet ε) S ∧ 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] (f x : ι → H) (A : ℝ), 0 ≤ A → (∀ j, Sm ε σ (x j)) → (∀ l ∈ S, ∀ z : ι → ℂ, ‖∑ j, z j • Dw σ l (x j)‖ ^ 2 ≤ A * ∑ j, ‖z j‖ ^ 2) → ‖∑ j, ⟪f j, x j⟫_ℂ‖ ^ 2 ≤ C * A * ∑ j, ‖f j‖ ^ 2 := by sorry
