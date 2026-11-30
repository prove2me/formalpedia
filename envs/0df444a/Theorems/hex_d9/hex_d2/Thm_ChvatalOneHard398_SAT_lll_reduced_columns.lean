-- Prove2me | Theorems.hex_d9.hex_d2.Thm_ChvatalOneHard398_SAT_lll_reduced_columns
-- name    : ChvatalOneHard398.SAT.lll_reduced_columns
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:34:40.842+00:00
-- url     : https://prove2.me/theorems/d9d2100d-e1ea-5b03-a080-580bbcbc6615
-- title:
--   The LLL basis ($\delta=3/4$) is size-reduced and satisfies $\|b^\circ_k\|^2\le 2\|b^\circ_{k+1}\|^2$
-- statement:
--   Let $B\in\mathbb Z^{n\times n}$ be a nonsingular integer matrix with $n\ge 1$, and let $C=\mathrm{LLL}(B)$ be the basis returned by the LLL algorithm with parameter $\delta=3/4$ (the platform's executable implementation `InfoLossLAR.WorstCase.NativeLLL.basis`, which reduces the columns of $B$). Write $c_1,\dots,c_n\in\mathbb R^n$ for the columns of $C$. Then $C$ is nonsingular, and for every family $g_1,\dots,g_n\in\mathbb R^n$ which is the Gram–Schmidt orthogonalization of $c_1,\dots,c_n$ — that is, the $g_k$ are pairwise orthogonal and
--
--   $$c_k-g_k\in\operatorname{span}_{\mathbb R}\{g_j : j<k\}\qquad(k=1,\dots,n)$$
--
--   — we have:
--
--   1. $g_k\neq 0$ for every $k$;
--   2. (size reduction) $|\langle c_k,g_j\rangle|\le \tfrac12\|g_j\|^2$ for all $j<k$, i.e. the Gram–Schmidt coefficients satisfy $|\mu_{kj}|\le\tfrac12$;
--   3. (Lovász condition with $\delta=3/4$) $\|g_k\|^2\le 2\,\|g_{k+1}\|^2$ for all $k<n$.
--
--   Iterating 3 gives $\|c_1\|=\|g_1\|\le 2^{(k-1)/2}\|g_k\|$ for every $k$, the property of LLL-reduced bases used in the proof of Lemma 25.
--
--   **Formalization Note.** The Gram–Schmidt family is quantified universally through its characterizing properties (orthogonality and triangularity), so the statement does not depend on a particular implementation of Gram–Schmidt orthogonalization; such a family is unique.
-- source:
--   Alberto Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems, STOC 2027 submission #398, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/398.pdf, proof of Lemma 25, p. 26 ("The LLL algorithm computes a basis B' of L with Gram–Schmidt vectors b°_1,...,b°_n and coefficients μ_kl with |μ_kl| ≤ 1/2 ... ‖b'_1‖ ≤ 2^{(k-1)/2}‖b°_k‖"); Lenstra–Lenstra–Lovász 1982, Factoring polynomials with rational coefficients, (1.4)–(1.5) and Prop. 1.6; Micciancio–Goldwasser 2002, Complexity of Lattice Problems, Chapter 2

import Mathlib
import Definitions.hex_3f.hex_fc.Def_LARLLL_CurrentData

theorem ChvatalOneHard398.SAT.lll_reduced_columns {n : ℕ} (hn : 0 < n)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    (InfoLossLAR.WorstCase.NativeLLL.basis B).det ≠ 0 ∧
    ∀ g : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ j k, j ≠ k → inner ℝ (g j) (g k) = 0) →
      (∀ k, (WithLp.toLp 2 (fun i => ((InfoLossLAR.WorstCase.NativeLLL.basis B) i k : ℝ)) :
          EuclideanSpace ℝ (Fin n)) - g k ∈ Submodule.span ℝ (g '' Set.Iio k)) →
      (∀ k, g k ≠ 0) ∧
      (∀ j k : Fin n, j < k →
        |inner ℝ (WithLp.toLp 2 (fun i => ((InfoLossLAR.WorstCase.NativeLLL.basis B) i k : ℝ)) :
          EuclideanSpace ℝ (Fin n)) (g j)| ≤ 1 / 2 * ‖g j‖ ^ 2) ∧
      (∀ k : Fin n, ∀ h : k.val + 1 < n, ‖g k‖ ^ 2 ≤ 2 * ‖g ⟨k.val + 1, h⟩‖ ^ 2) := by sorry
