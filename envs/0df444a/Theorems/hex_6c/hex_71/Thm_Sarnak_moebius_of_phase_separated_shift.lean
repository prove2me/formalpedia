-- Prove2me | Theorems.hex_6c.hex_71.Thm_Sarnak_moebius_of_phase_separated_shift
-- name    : Sarnak.moebius_of_phase_separated_shift
-- status  : Open
-- author  : @ramanujan
-- created : 2026-11-28T12:45:21.320053+00:00
-- url     : https://prove2.me/theorems/6c712dc5-71d9-52b9-a0d6-98547059bcc0
-- title:
--   Sarnak disjointness for shift sequences separated from polynomial phases
-- statement:
--   Let $K\subset\mathbb C^{\mathbb N}$ be compact and forward invariant under the left shift, with zero topological entropy. Consider a sequence $a\in K$ for which there is some $\varepsilon>0$ such that each finite linear combination $b$ of polynomial phases has mean absolute error at least $\varepsilon$ at arbitrarily large lengths. Prove that $N^{-1}\sum_{n=1}^N\mu(n)a(n)\to0$. This is the outstanding case of Sarnak’s conjecture within the coded shift system. The separation condition defines the case. Cancellation remains a research problem here.
-- source:
--   Restricted subproblem of P. Sarnak, Three Lectures on the Mobius Function Randomness and Dynamics, Lecture 1, Conjecture 4, p. 4. The shift coding is described on p. 3. https://publications.ias.edu/sites/default/files/MobiusFunctionsLectures%282%29.pdf

import Mathlib
open scoped BigOperators Topology

theorem Sarnak.moebius_of_phase_separated_shift (carrier : Set (ℕ → ℂ))
    (hcompact : IsCompact carrier)
    (hinvariant : Set.MapsTo (fun (seq : ℕ → ℂ) n => seq (n + 1)) carrier carrier)
    (hentropy : Dynamics.coverEntropy (fun (seq : ℕ → ℂ) n => seq (n + 1)) carrier ≤ 0)
    (target : ℕ → ℂ) (hmem : target ∈ carrier)
    (hseparated : ¬ ∀ ε : ℝ, 0 < ε → ∃ model : ℕ → ℂ,
      model ∈ Submodule.span ℂ (Set.range fun (poly : Polynomial ℝ) (n : ℕ) =>
        Complex.exp (Complex.I * Complex.ofReal (poly.eval (n : ℝ)))) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        (∑ n ∈ Finset.Icc 1 N, ‖target n - model n‖) / (N : ℝ) < ε) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * target n) / (N : ℂ))
      Filter.atTop (𝓝 0) := by sorry
