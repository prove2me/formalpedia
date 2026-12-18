-- Prove2me | Theorems.hex_b4.hex_95.Thm_OneGateComplexity_lemma_1
-- name    : OneGateComplexity.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:31.268345+00:00
-- url     : https://prove2.me/theorems/b4957333-d9c9-5da7-9601-30b18e2e0d52
-- title:
--   Lemma 1 — small-ball bound from a uniform frame-operator bound (random Pauli rotations)
-- statement:
--   Fix $n$, $T$ and nonidentity Pauli strings $P_1,\dots,P_T$; probability and expectation are the Haar (uniform) measure on $\mathbb T^T$. Let $a_j:\mathbb T^T\to\{0,1\}$ be measurable with $\partial_ja_j=0$, i.e. $a_j(\theta)$ does not depend on $\theta_j$. Suppose that, for some $B>0$,
--   $$S(\theta)=\sum_{j=1}^Ta_j(\theta)|X_j(\theta)\rangle\langle X_j(\theta)|\preceq B\,I_{\mathfrak g_n}\qquad\forall\theta\in\mathbb T^T\quad(3.1).$$
--   Then for every $V\in U(N)$,
--   $$\mathbb P[d_2(U(\theta),V)\le1]\le\mathbb P\Big[K(\theta)<\tfrac T2\Big]+\exp\Big(-\frac T{16B}\Big),\qquad K=\sum_ja_j.$$
--
--   Differences from the source:
--   - reading: ∂_j a_j = 0 for a {0,1}-valued a_j → a_j(θ) does not depend on θ_j: a j (Function.update θ j t) = a j θ for all t; reason: the paper introduces a_j as 'a function independent of θ_j' (pp. 6–7)
--   - reading: selectors a_j with no stated measurability → hypothesis Measurable (a j) for every j; reason: the statement's P[K < …] and the proof's expectations E[a_j …] presuppose measurable selectors; every selector the paper constructs is measurable
--   - encoding: operators on the real Hilbert space g_n, Loewner order ⪯, |X⟩⟨X|, I_{g_n}, Tr → real D×D matrices GOp n in the orthonormal Pauli basis p°_n of g_n; A ⪯ B as (B − A).PosSemidef; |X⟩⟨X| = vecMulVec (coord X) (coord X); I = 1; Tr = Matrix.trace; reason: eq. (2.1): p°_n is an orthonormal basis of g_n, so the coordinate map is an isometry; same instances
--   - encoding: θ ∈ 𝕋^T = (ℝ/2πℤ)^T, a_j : 𝕋^T → {0,1}, 1-based j → θ : Fin T → AddCircle (2π), a j : (Fin T → AddCircle (2π)) → Bool, 0-based j; reason: Lean convention; same instances
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Lemma 1, p. 7

import Mathlib
import Definitions.hex_4c.hex_4c.Def_OneGateComplexity_PauliRotations

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Lemma 1 (arXiv:2609.17457v1, p. 7). Fix nonidentity Pauli strings `P_1, …, P_T`; probability is
the Haar measure on the torus `𝕋^T`. Let `a_j : 𝕋^T → {0,1}` be measurable and independent of `θ_j`
(`∂_j a_j = 0`), with `S(θ) = Σ_j a_j(θ) |X_j(θ)⟩⟨X_j(θ)| ⪯ B I_{g_n}` for every `θ` (3.1), `B > 0`.
Then for every `V ∈ U(N)`, `P[d₂(U(θ), V) ≤ 1] ≤ P[K(θ) < T/2] + exp(−T/(16B))`, `K = Σ_j a_j`. -/
theorem lemma_1 (n T : ℕ) (P : Fin T → NIPauli n) (B : ℝ) (hB : 0 < B)
    (a : Fin T → (Fin T → Angle) → Bool) (ha_meas : ∀ j, Measurable (a j))
    (ha_inv : ∀ (j : Fin T) (θ : Fin T → Angle) (t : Angle), a j (Function.update θ j t) = a j θ)
    (hS : ∀ θ : Fin T → Angle,
      loewnerLE (frameOp (fun j => a j θ) (Xrot (withAngles P θ))) (B • (1 : GOp n)))
    (V : UN n) :
    (angleLaw T).real {θ | d2 (rotU (withAngles P θ)) (V : Mat n) ≤ 1} ≤
      (angleLaw T).real {θ | (selCount (fun j => a j θ) : ℝ) < (T : ℝ) / 2} +
        Real.exp (-(T : ℝ) / (16 * B)) := by sorry

end OneGateComplexity
