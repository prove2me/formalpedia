-- Prove2me | Theorems.hex_5b.hex_37.Thm_OneGateComplexity_lemma_3
-- name    : OneGateComplexity.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:22.79904+00:00
-- url     : https://prove2.me/theorems/5b37670f-bfc4-5d10-abf5-d03285aa06fb
-- title:
--   Lemma 3 — setwise small-ball bound from a frame-operator bound (all-to-all circuits)
-- statement:
--   Consider the all-to-all 2-local random circuit with $T$ gates and a choice of weight-two Paulis $P_e$. Let $a_j:\Omega_T\to\{0,1\}$ be measurable selectors with $\partial_ja_j=0$ for all $j$ (invariance under $G_j\mapsto G_je^{ihP_{e_j}}$), and suppose that for some $B>0$ and every gate sequence
--   $$S=\sum_ja_j|X_j\rangle\langle X_j|\preceq B\,I_{\mathfrak g_n}.$$
--   Then for every $k>0$ and every nonempty finite set $\mathcal V\subset U(N)$ with $\log|\mathcal V|\le k/(64B)$,
--   $$\mathbb P\Big[\min_{V\in\mathcal V}d_2(U_T,V)\le1\Big]\le2\,\mathbb P[K<k]+\exp\Big(-\frac k{64B}\Big),\qquad K=\sum_ja_j.$$
--
--   Differences from the source:
--   - reading: ∂_j a_j = 0, ∂_j the left-invariant vector field of the flow G_j ↦ G_j e^{ihP_{e_j}} → FlowInvariant pe j (a j): a_j is unchanged when G_j is replaced by G_j e^{ihP_{e_j}} for any h ∈ ℝ (support and other gates fixed); reason: for a {0,1}-valued function vanishing of the derivative along the flow is invariance along it
--   - reading: selectors a_j with no stated measurability → hypothesis Measurable (a j) for every j; reason: the statement's P[K < …] and the proof's expectations E[a_j …] presuppose measurable selectors; every selector the paper constructs is measurable
--   - encoding: a fixed weight-two Pauli P_e on each pair e (e.g. Z⊗Z) → an arbitrary choice pe : PairPauliChoice n, universally quantified; reason: the paper fixes any such choice; the statement holds for each
--   - encoding: operators on the real Hilbert space g_n, Loewner order ⪯, |X⟩⟨X|, I_{g_n}, Tr → real D×D matrices GOp n in the orthonormal Pauli basis p°_n of g_n; A ⪯ B as (B − A).PosSemidef; |X⟩⟨X| = vecMulVec (coord X) (coord X); I = 1; Tr = Matrix.trace; reason: eq. (2.1): p°_n is an orthonormal basis of g_n, so the coordinate map is an isometry; same instances
--   - encoding: min_{V∈𝒱} d₂(U_T, V) ≤ 1 for a nonempty finite 𝒱 → ∃ V ∈ 𝒱, d₂(U_T, V) ≤ 1 (𝒱 : Finset (U(N)), 𝒱.Nonempty); reason: the minimum over a finite nonempty set is attained; same event
--   - encoding: n qubits with at least one pair (n ≥ 2 implicit) → every n : ℕ; reason: for n ≤ 1 there is no pair of qubits, the one-gate law is the zero measure and the claim holds trivially for T ≥ 1; no instance of the source is changed
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Lemma 3, p. 11

import Mathlib
import Definitions.hex_5b.hex_f1.Def_OneGateComplexity_Flow

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Lemma 3 (arXiv:2609.17457v1, p. 11). All-to-all 2-local random circuit with `T` gates, a choice
of weight-two Paulis `P_e`, and measurable selectors `a_j : Ω_T → {0,1}` with `∂_j a_j = 0` and
`S = Σ_j a_j |X_j⟩⟨X_j| ⪯ B I_{g_n}` for every gate sequence (`B > 0`). Then for every `k > 0` and
every nonempty finite `𝒱 ⊂ U(N)` with `log |𝒱| ≤ k/(64B)`,
`P[min_{V ∈ 𝒱} d₂(U_T, V) ≤ 1] ≤ 2 P[K < k] + exp(−k/(64B))`, `K = Σ_j a_j`. -/
theorem lemma_3 (n T : ℕ) (pe : PairPauliChoice n) (B : ℝ) (hB : 0 < B)
    (a : Fin T → (Fin T → Gate n) → Bool) (ha_meas : ∀ j, Measurable (a j))
    (ha_flow : ∀ j, FlowInvariant pe j (a j))
    (hS : ∀ ω : Fin T → Gate n,
      loewnerLE (frameOp (fun j => a j ω) (Xgate pe ω)) (B • (1 : GOp n)))
    (k : ℝ) (hk : 0 < k) (𝒱 : Finset (UN n)) (h𝒱 : 𝒱.Nonempty)
    (hlog : Real.log (𝒱.card : ℝ) ≤ k / (64 * B)) :
    (circuitLaw n T).real {ω | ∃ V ∈ 𝒱, d2 (circuitU ω) (V : Mat n) ≤ 1} ≤
      2 * (circuitLaw n T).real {ω | (selCount (fun j => a j ω) : ℝ) < k} +
        Real.exp (-k / (64 * B)) := by sorry

end OneGateComplexity
