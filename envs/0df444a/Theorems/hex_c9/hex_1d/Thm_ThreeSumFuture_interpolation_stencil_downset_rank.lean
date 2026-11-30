-- Prove2me | Theorems.hex_c9.hex_1d.Thm_ThreeSumFuture_interpolation_stencil_downset_rank
-- name    : ThreeSumFuture.interpolation_stencil_downset_rank
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:38:06.604948+00:00
-- url     : https://prove2.me/theorems/c91dcab1-f7c6-5f25-98cf-45d9c89ad2ef
-- title:
--   A rank bound for unions of coefficient extraction stencils
-- statement:
--   For each exponent vector $q$ in a finite query family $Q$, let $S_q$ be a finite list of evaluation nodes. Assume some linear combination of those node evaluations recovers the coefficient of $x^q$ on all polynomials of total degree at most $|q|$.
--
--   Let $D$ be any finite set of exponent vectors lying coordinatewise below words of $Q$. Then
--   $$|D|\leq\left|\bigcup_{q\in Q}S_q\right|.$$
--
--   The nodes and coefficients can vary arbitrarily with the query. The bound applies to coefficient-extraction alternatives to the binomial stencils in selected ternary convolutions.
-- source:
--   Original coefficient-recovery lemma for alternatives to the ternary 3SUM transform. Context: Timothy M. Chan, 3SUM Made Simpler (Without Matrix Multiplication), Sections 2.1 and 3.1, https://arxiv.org/abs/2610.42012

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

open scoped BigOperators

set_option maxHeartbeats 1000000

theorem ThreeSumFuture.interpolation_stencil_downset_rank {I E K : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [Field K]
    (point : E → I → K) (queries below : Finset (I → ℕ))
    (stencil : (I → ℕ) → Finset E) (coeff : (I → ℕ) → E → K)
    (hbelow : ∀ r ∈ below, ∃ q ∈ queries, ∀ i, r i ≤ q i)
    (hexact : ∀ q ∈ queries, ∀ a : I → ℕ, (∑ i, a i) ≤ ∑ i, q i →
      (∑ e ∈ stencil q, coeff q e * ∏ i, point e i ^ a i) = if a = q then 1 else 0) :
    below.card ≤ (queries.biUnion stencil).card := by sorry
