-- Prove2me | Theorems.hex_ad.hex_4c.Thm_FurrerMinMax_lemma_5
-- name    : FurrerMinMax.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:51.370996+00:00
-- url     : https://prove2.me/theorems/ad4c1967-3b1b-5ade-bb33-7fb4c6c4abcc
-- title:
--   Lemma 5: $\|A_kT-AT\|_1\to0$ and $\|TA_k-TA\|_1\to0$ for bounded $A_k\to A$ strongly and $T\in\tau_1$ (corrected: $k\to\infty$)
-- statement:
--   Let $H$ be a separable Hilbert space, $A_k,A\in L(H)$ with $\sup_k\|A_k\|<\infty$ and $A_k\to A$ in the strong operator topology, and $T\in\tau_1(H)$. Then $\lim_{k\to\infty}\|A_kT-AT\|_1=0$ and $\lim_{k\to\infty}\|TA_k-TA\|_1=0$ (a special case of Grümm's theorem).
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - correction: convergence in the weak/strong operator topology defined with lim_{k→0} (p. 3) → limits as k → ∞ (WOTTendsto, SOTTendsto use Filter.atTop); reason: typo: the sequences are indexed by k ∈ ℕ, p. 4 says "as k → ∞" and Proposition 1 writes lim_{k→∞}; a limit k → 0 of a sequence is meaningless
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
-- source:
--   arXiv:1004.1386v2, Lemma 5, p. 13

import Mathlib
import Definitions.hex_ab.hex_a1.Def_FurrerMinMax_Operators

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Lemma 5 (arXiv:1004.1386v2, p. 13; a special case of Grümm's theorem). If `A_k, A ∈ L(H)`,
`sup_k ‖A_k‖ < ∞`, `A_k → A` in the strong operator topology and `T ∈ τ₁(H)`, then
`‖A_k T − A T‖₁ → 0` and `‖T A_k − T A‖₁ → 0`. -/
theorem lemma_5 {ι : Type*} [Countable ι] (A : ℕ → Op ι) (A₀ : Op ι)
    (hbdd : BddAbove (Set.range fun k => ‖A k‖)) (hconv : SOTTendsto A A₀) (T : Op ι)
    (hT : IsTraceClass T) :
    Tendsto (fun k => traceNorm (A k * T - A₀ * T)) atTop (𝓝 0) ∧
      Tendsto (fun k => traceNorm (T * A k - T * A₀)) atTop (𝓝 0) := by sorry

end FurrerMinMax
