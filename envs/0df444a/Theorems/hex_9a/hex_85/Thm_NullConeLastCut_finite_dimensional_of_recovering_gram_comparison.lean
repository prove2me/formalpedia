-- Prove2me | Theorems.hex_9a.hex_85.Thm_NullConeLastCut_finite_dimensional_of_recovering_gram_comparison
-- name    : NullConeLastCut.finite_dimensional_of_recovering_gram_comparison
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T21:56:23.412286+00:00
-- url     : https://prove2.me/theorems/9a857b56-e58a-4a89-95e7-07b83cdc269c
-- title:
--   Finite dimensionality from recovering reflected columns and uniform Gram comparison
-- statement:
--   Let $E$ be the complex sector whose dimension is at issue and let $H$ be the reflected Hilbert space used to compute the signed cut. For a nonempty finite set $P$ of whole cycles write $v_P=\sum_{c\in P}u_c$, and use the same signed amplitude $Z(P)=\operatorname{Re}\langle v_P,Xv_P\rangle$ throughout.
--
--   Assume the orthogonal stage columns recover each exact column in norm and their total squared norm is the trace of the exact positive-contraction Gram matrix in the absolute reflected normalization. Assume the regular comparison Gram matrices satisfy a positive cutoff-independent order sandwich and a positive uniform replica ratio. If infinite dimension of $E$ would give infinitely many cycle labels and $Z(P)\le-\gamma|P|$ on every nonempty finite cut for a fixed $\gamma>0$, prove that $E$ is finite-dimensional. This is a sufficient-conditions theorem for the signed-cut route in §5.2. The recovery, normalization, uniform comparison and negative growth are hypotheses of the statement.
-- source:
--   Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, §5.2, Eq. (5.38). Conditional mathematical reduction. https://arxiv.org/html/2611.34924v1#S5.E38

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finite

open Filter
open scoped BigOperators Topology
open scoped Matrix MatrixOrder ComplexOrder

theorem NullConeLastCut.finite_dimensional_of_recovering_gram_comparison
    {E H Cycle : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq Cycle] [Nonempty Cycle]
    (kept : ℕ → Finset Cycle) (column : ℕ → Cycle → H) (exactColumn : Cycle → H)
    (X : H →L[ℂ] H)
    (size : ℕ → ℕ) (A S : (n : ℕ) → Matrix (Fin (size n)) (Fin (size n)) ℂ)
    (α β ρ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (orthogonal : ∀ n c d, c ≠ d → inner ℂ (column n c) (column n d) = 0)
    (recovers : ∀ c, Tendsto (fun n => if c ∈ kept n then column n c else 0)
      atTop (𝓝 (exactColumn c)))
    (mass : ∀ n, (∑ c ∈ kept n, ‖column n c‖ ^ 2) = (A n).trace.re)
    (positiveA : ∀ n, 0 ≤ A n) (contractionA : ∀ n, A n ≤ 1)
    (nonzeroA : ∀ n, 0 < (A n).trace.re) (positiveS : ∀ n, 0 ≤ S n)
    (lower : ∀ n, α • S n ≤ A n) (upper : ∀ n, A n ≤ β • S n)
    (regular : ∀ n, ρ * (S n).trace.re ^ 2 ≤ ((S n) ^ 2).trace.re)
    {margin : ℝ} (positive : 0 < margin)
    (infinitely_many_cycles : ¬ FiniteDimensional ℂ E → Infinite Cycle)
    (negative_growth : ¬ FiniteDimensional ℂ E → ∀ P : Finset Cycle, P.Nonempty →
      (inner ℂ (∑ c ∈ P, exactColumn c) (X (∑ c ∈ P, exactColumn c))).re ≤
        -margin * (P.card : ℝ)) : FiniteDimensional ℂ E := by sorry
