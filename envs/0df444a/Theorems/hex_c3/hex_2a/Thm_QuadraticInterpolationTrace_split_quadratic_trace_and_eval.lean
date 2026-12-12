-- Prove2me | Theorems.hex_c3.hex_2a.Thm_QuadraticInterpolationTrace_split_quadratic_trace_and_eval
-- name    : QuadraticInterpolationTrace.split_quadratic_trace_and_eval
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T12:54:12.221074+00:00
-- url     : https://prove2.me/theorems/c32a1acb-bf1a-5c97-a5e6-531ae6defc1e
-- title:
--   Trace and evaluation in a split quadratic quotient
-- statement:
--   Let $R$ be a commutative ring and $a,b\in R$ with $a-b$ a unit. Write $u=(a-b)^{-1}$ and $A=R[X]/((X-a)(X-b))$.
--
--   Evaluation at $a$ and $b$ gives an $R$-algebra isomorphism from $A$ to $R\times R$. The trace of multiplication by the class of $P$ is $P(a)+P(b)$.
--
--   For any $x\in R$ satisfying $(x-a)(x-b)=0$, including a root different from both $a$ and $b$, the evaluation is
--   $$P(x)=P(b)+u(P(a)-P(b))(x-b).$$
--
--   [The Stacks Project, Chinese remainder theorem](https://stacks.math.columbia.edu/tag/00DT)
-- source:
--   The Stacks Project, Lemma 10.15.4 (Chinese remainder), https://stacks.math.columbia.edu/tag/00DT. Split-quadratic interpolation and trace in Lean handoff S18.

import Mathlib
open Polynomial

theorem QuadraticInterpolationTrace.split_quadratic_trace_and_eval {R : Type*} [CommRing R] (a b u : R)
    (hu : u * (a - b) = 1) :
    (∃ e : AdjoinRoot ((X - C a) * (X - C b)) ≃ₐ[R] R × R,
      ∀ P : R[X], e (AdjoinRoot.mk _ P) = (P.eval a, P.eval b)) ∧
    (∀ P : R[X],
      Algebra.trace R (AdjoinRoot ((X - C a) * (X - C b))) (AdjoinRoot.mk _ P) =
        P.eval a + P.eval b) ∧
    (∀ (P : R[X]) (x : R), (x - a) * (x - b) = 0 →
      P.eval x = P.eval b + u * (P.eval a - P.eval b) * (x - b)) := by sorry
