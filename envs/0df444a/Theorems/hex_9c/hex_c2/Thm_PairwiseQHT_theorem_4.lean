-- Prove2me | Theorems.hex_9c.hex_c2.Thm_PairwiseQHT_theorem_4
-- name    : PairwiseQHT.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:18.897923+00:00
-- url     : https://prove2.me/theorems/9cc2ad0c-ab83-5ca9-97d8-108b46db2166
-- title:
--   Theorem 4 — one-shot Chernoff bound Err^pg_N ≤ 4 Σ_{i<j} α(s_ij) Tr A_i^{1−s_ij} A_j^{s_ij}, α(s) ∈ [1/2, 1) optimal
-- statement:
--   (1) For every finite ensemble $A_1,\dots,A_N\ge0$ of positive trace-class operators on a complex Hilbert space of any dimension and every choice of exponents $s_{ij}\in(0,1)$ for $i<j$,
--   $$\mathrm{Err}^{\mathrm{pg}}_N\ \le\ 4\sum_{i<j}\alpha(s_{ij})\operatorname{Tr}A_i^{1-s_{ij}}A_j^{s_{ij}},\qquad \alpha(s)=s^s(1-s)^{1-s}.$$
--   (2) $\alpha(s)\in[1/2,1)$ for $s\in(0,1)$.
--   (3) The coefficient $\alpha(s)$ is optimal for each pair: for $s\in(0,1)$, every pair $X,Y\ge0$ (on $\mathbb C^d$, any $d$) satisfies $\langle X^{1/2}Y^{1/2},(L_X+R_Y)^{-1}(X^{1/2}Y^{1/2})\rangle\le\alpha(s)\operatorname{Tr}X^{1-s}Y^s$, and for every $C'<\alpha(s)$ some pair $X,Y\ge0$ violates the bound with $C'$ in place of $\alpha(s)$.
--
--   Differences from the source:
--   - reading: "in finite or infinite dimension" (A_i ≥ 0) → every complex Hilbert space H (no separability assumed), each A_i positive (0 ≤ A_i, Loewner order) and trace class (published IsModulusTraceClass); reason: the traces in Eqs. (2)-(3) need trace class; every trace-class operator has separable support, so allowing non-separable H changes no instance
--   - encoding: Tr of positive-operator products (real numbers) → real part of the basis-sum trace tr = basisOperatorTrace (published module QAlgorithms_Papers_Independent_Next46_P02); reason: the traces are real; same values
--   - encoding: M_i^pg = S^{-1/2} A_i S^{-1/2}, S^{-1/2} the inverse square root on supp S → pgm A i = the bounded self-adjoint operator M vanishing on ker S with S^{1/2} M S^{1/2} = A_i (IsPGMElement); reason: S^{-1/2} is unbounded in infinite dimension while M_i^pg is bounded; the characterization determines exactly the paper's operator (in finite dimension it is the matrix S^{-1/2}A_iS^{-1/2})
--   - encoding: A^{1−s}, A^s → Mathlib's continuous-functional-calculus power A ^ (s : ℝ) (CFC.rpow); reason: for s ∈ (0, 1) and A ≥ 0 this is the usual operator power
--   - encoding: exponents s_ij ∈ (0, 1) for the pairs i < j → s : Fin N → Fin N → ℝ with 0 < s i j < 1 whenever i < j; reason: only the entries with i < j are used
--   - reading: "The coefficient α(s_ij) is optimal for all pairs i, j with i < j" → for each s ∈ (0, 1), α(s) is the least constant C' with harm(X, Y) ≤ C' Tr X^{1−s}Y^s for all positive X, Y on every ℂ^d (bound with α(s), and a violating pair for each C' < α(s)); harm(X, Y) is the left side of Eq. (14) with the Moore–Penrose inverse; reason: the clause does not say for which inequality; the proof (Eqs. (23)-(24), p. 5) shows exactly that α(s) is the least constant in this per-pair bound (sup_{t>0} t^s/(t+1) = α(s)); the global reading (no constant below 4α(s) in (22)) is not proved in the paper
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Theorem 4, p. 4

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_45.hex_c6.Def_PairwiseQHT_Errors
import Definitions.hex_ac.hex_c0.Def_PairwiseQHT_Superop

open QAlgorithms.Papers.Independent.Next46.P02
open scoped ComplexOrder

namespace PairwiseQHT

/-- Lee–Lami, arXiv:2609.28440v1, Theorem 4 (one-shot Chernoff distance), p. 4: (1) for every
finite ensemble `A_1, …, A_N ≥ 0` (trace class) on a complex Hilbert space of any dimension and
exponents `s_ij ∈ (0, 1)` (`i < j`),
`Err^pg_N ≤ 4 Σ_{i<j} α(s_ij) Tr A_i^{1−s_ij} A_j^{s_ij}` (22); (2) `α(s) = s^s(1 − s)^{1−s}
∈ [1/2, 1)` for `s ∈ (0, 1)`; (3) `α(s)` is optimal: it is the least constant `C'` with
`⟨X^{1/2}Y^{1/2}, (L_X + R_Y)^{-1}(X^{1/2}Y^{1/2})⟩ ≤ C' Tr X^{1−s}Y^s` for all `X, Y ≥ 0`
(Eqs. (23)-(24), the per-pair bound of the proof). -/
theorem theorem_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (∀ (N : ℕ) (A : Fin N → H →L[ℂ] H), (∀ i, 0 ≤ A i) → (∀ i, IsModulusTraceClass (A i)) →
      ∀ s : Fin N → Fin N → ℝ, (∀ i j, i < j → 0 < s i j ∧ s i j < 1) →
      errPGM A ≤ 4 * ∑ i, ∑ j ∈ Finset.Ioi i,
        alpha (s i j) * (tr (A i ^ (1 - s i j) * A j ^ (s i j))).re) ∧
    (∀ s : ℝ, 0 < s → s < 1 → 1 / 2 ≤ alpha s ∧ alpha s < 1) ∧
    (∀ s : ℝ, 0 < s → s < 1 →
      (∀ (d : ℕ) (X Y : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)),
        0 ≤ X → 0 ≤ Y → harm X Y ≤ alpha s * (tr (X ^ (1 - s) * Y ^ s)).re) ∧
      (∀ C' : ℝ, C' < alpha s → ∃ (d : ℕ)
        (X Y : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)),
        0 ≤ X ∧ 0 ≤ Y ∧ C' * (tr (X ^ (1 - s) * Y ^ s)).re < harm X Y)) := by sorry
