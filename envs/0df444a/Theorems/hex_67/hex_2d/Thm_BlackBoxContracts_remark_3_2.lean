-- Prove2me | Theorems.hex_67.hex_2d.Thm_BlackBoxContracts_remark_3_2
-- name    : BlackBoxContracts.remark_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:28.298482+00:00
-- url     : https://prove2.me/theorems/672dd0f9-c517-598b-a2ee-96a0325db957
-- title:
--   Remark 3.2 — Theorem 3.1 (existence, constant 1/112) for arbitrary normalized non-negative per-agent cost functions
-- statement:
--   Let each agent $i$ have a cost function $c_i$ on subsets of $A_i$ with $c_i(\emptyset)=0$ and $c_i\ge0$ (not necessarily monotone or additive), and let $f$ be XOS. For every contract $\alpha^\star$ and every CCE $D^\star$ of $\alpha^\star$ there are a contract $\alpha$ and a PNE $S$ of $\alpha$ with $(1-\sum_i\alpha_i)f(S)\ge\frac1{112}(1-\sum_i\alpha^\star_i)\,\mathbb E_{S^\star\sim D^\star}[f(S^\star)]$.
--
--   Differences from the source:
--   - reading: Theorem 3.1 holds for arbitrary normalized non-negative cost functions → the existence part of Theorem 3.1 with constant 1/112 for such cost functions (no algorithmic part); reason: the remark rests on 'the proof of Theorem 3.1', which proves existence; the algorithm queries demand sets at additive prices c_j/α_i, which do not exist for non-additive costs
--   - reading: Ω(1) → 1/112; reason: the constant of the proof of Theorem 3.1 (Cases A, B, C: 4/17, 1/20, 1/112)
--   - encoding: c_i : 2^{A_i} → ℝ≥0 → M.cost i : Finset T → ℝ, with cost i ∅ = 0 and cost i X ≥ 0 for X ⊆ A_i; reason: the model only evaluates cost i on subsets of A_i
--   - encoding: standing assumptions f ≥ 0, f(∅) = 0, f monotone (p. 9) → not repeated; reason: XOS with non-negative clauses implies all three
-- source:
--   arXiv:2511.19358v1, Remark 3.2, p. 12

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Remark 3.2** (arXiv:2511.19358v1, p. 12). The proof of Theorem 3.1 does not use the additivity
of the cost functions, and thus Theorem 3.1 holds even when each agent has an arbitrary normalized
(not necessarily monotone) non-negative combinatorial cost function `c_i : 2^{A_i} → ℝ_{≥0}`.

The existence part of Theorem 3.1, with constant `1/112`, for a model `M` whose agent `i` has the
cost function `M.cost i` on subsets of `A_i` with `c_i(∅) = 0` and `c_i ≥ 0`. -/
theorem remark_3_2 {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (M : Model ι T) (αs : ι → ℝ) (Ds : PMF (Finset T))
    (hf : IsXOS M.f) (hc0 : ∀ i, M.cost i ∅ = 0) (hc : ∀ i, ∀ X ⊆ M.actions i, 0 ≤ M.cost i X)
    (hαs : IsContract αs) (hD : M.IsCCE αs Ds) :
    ∃ (α : ι → ℝ) (S : Finset T), IsContract α ∧ M.IsPNE α S ∧
      (1 / 112) * ((1 - ∑ i, αs i) * expect Ds M.f) ≤ (1 - ∑ i, α i) * M.f S := by sorry

end BlackBoxContracts
