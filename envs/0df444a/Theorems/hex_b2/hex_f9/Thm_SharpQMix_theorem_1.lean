-- Prove2me | Theorems.hex_b2.hex_f9.Thm_SharpQMix_theorem_1
-- name    : SharpQMix.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:48.776959+00:00
-- url     : https://prove2.me/theorems/b2f98e01-0815-597d-9fb9-12a49cc7438d
-- title:
--   Theorem 1 — $\|[A,\log B]_{\mathcal H_0}\|_1\le h_2(p)$ for $0\le A\le B$ trace class, with optimal constant $1$
-- statement:
--   Let $A,B\in\mathcal S_1(\mathcal H)$ be positive operators on a separable complex Hilbert space with
--
--   $$
--   0\le A\le B,\qquad\operatorname{Tr}A=p\in[0,1],\qquad\operatorname{Tr}B=1.
--   $$
--
--   Let $\mathcal H_0=(\ker B)^\perp$ and let $D_0$ be the linear span of an orthonormal eigenbasis $(e_j)$ of the positive compact operator $B|_{\mathcal H_0}$. Then:
--
--   1. the sesquilinear form $c(x,y)=\langle x,A\log B\,y\rangle-\langle\log B\,x,Ay\rangle$, $x,y\in D_0$, has a unique bounded representative $[A,\log B]_{\mathcal H_0}$ on $\mathcal H_0$;
--   2. it is trace class and
--   $$
--   \|[A,\log B]_{\mathcal H_0}\|_1\le h_2(p)=-p\log p-(1-p)\log(1-p);
--   $$
--   3. the inequality is optimal: for every $c<1$ there is an admissible pair (on a finite-dimensional space) with $\|[A,\log B]_{\mathcal H_0}\|_1>c\,h_2(p)$.
--
--   This proves the conjecture of Mariën, Audenaert, Van Acoleyen and Verstraete that the optimal constant in $\|[A,\log B]\|_1\le c\,h_2(p)$ is $c=1$, and gives a dimension-independent bound on how fast unitary evolution of one component can change the entropy of a binary quantum ensemble.
--
--   Differences from the source:
--   - reading: Hilbert space (scalars unspecified) → complex Hilbert space; reason: the quantum-mechanical setting of the paper
--   - reading: 'satisfies the optimal inequality' → clause 3: for every $c<1$ there are $m$ and an admissible pair on $\mathbb C^m$ with an eigenbasis and representative $D$ such that $c\,h_2(p)<\|D\|_1$; reason: 'Optimality … no constant below 1 can hold universally' (pp. 2–3) is the meaning of 'optimal'; the witnesses are family (17)
--   - encoding: $\operatorname{Tr}\tau=1$ (resp. $\operatorname{Tr}A=p$, $\operatorname{Tr}B=1$) for positive trace-class operators → $\|\tau\|_1=1$ (resp. $\|A\|_1=p$, $\|B\|_1=1$) with the published Schatten 1-norm; reason: for a positive trace-class operator the trace equals the trace norm
--   - encoding: $\log B$ on $D_0$ (the unbounded self-adjoint operator on $\mathcal H_0$) → $x\mapsto\sum_j\log b_j\langle e_j,x\rangle e_j$ on $D_0$, with $b_j=\langle e_j,Be_j\rangle$; reason: on $D_0$ the two agree; $D_0$ is all the form (5) uses
--   - encoding: 'an orthonormal eigenbasis' → every Hilbert basis $(e_j)_{j\in\iota}$ of $\mathcal H_0$ with $Be_j=b_je_j$, over an arbitrary index type; reason: the statement holds for each eigenbasis; the index set is countable automatically
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, Theorem 1, p. 1 (PDF p. 1)

import Mathlib
import Definitions.hex_10.hex_e8.Def_SharpQMix_Operator

open scoped InnerProductSpace
open TeschlQM.TraceClass

universe u v

namespace SharpQMix

/-- **Theorem 1** (arXiv:2609.39814v1, Eqs. (4)–(6), p. 1), with the optimality of the constant
(Eqs. (17)–(19), pp. 2–3).

(a) Let `A, B ∈ S₁(H)` be positive operators on a separable complex Hilbert space with
`0 ≤ A ≤ B`, `Tr A = p ∈ [0, 1]`, `Tr B = 1`. Let `H₀ = (ker B)^⊥` and let `D₀` be the linear span
of an orthonormal eigenbasis `(e_j)` of `B|H₀`. Then the sesquilinear form
`c(x, y) = ⟨x, A log B y⟩ − ⟨log B x, A y⟩` on `D₀` has a unique bounded representative
`[A, log B]_{H₀}` on `H₀`; it is trace class and `‖[A, log B]_{H₀}‖₁ ≤ h₂(p)`.

(b) The inequality is optimal: for every `c < 1` some admissible pair (on a finite-dimensional
space) has `‖[A, log B]_{H₀}‖₁ > c h₂(p)`. -/
theorem theorem_1 :
    (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] (A B : H →L[ℂ] H) (p : ℝ), IsAdmissible A B p →
      ∀ {ι : Type v} (e : HilbertBasis ι ℂ (H0 B)), IsEigenbasis B e →
        (∃! D : H0 B →L[ℂ] H0 B, RepresentsForm A B e D) ∧
        ∀ D : H0 B →L[ℂ] H0 B, RepresentsForm A B e D →
          IsTraceClass D ∧ schattenNorm 1 D ≤ ENNReal.ofReal (Real.binEntropy p)) ∧
    (∀ c : ℝ, c < 1 →
      ∃ (m : ℕ) (A B : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) (p : ℝ),
        IsAdmissible A B p ∧
        ∃ (ι : Type) (e : HilbertBasis ι ℂ (H0 B)), IsEigenbasis B e ∧
          ∃ D : H0 B →L[ℂ] H0 B, RepresentsForm A B e D ∧
            ENNReal.ofReal (c * Real.binEntropy p) < schattenNorm 1 D) := by sorry

end SharpQMix
