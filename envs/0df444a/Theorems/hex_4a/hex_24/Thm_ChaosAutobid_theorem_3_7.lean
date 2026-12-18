-- Prove2me | Theorems.hex_4a.hex_24.Thm_ChaosAutobid_theorem_3_7
-- name    : ChaosAutobid.theorem_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:35.618482+00:00
-- url     : https://prove2.me/theorems/4a248675-96a4-5e95-97e5-96ad0018cec4
-- title:
--   Theorem 3.7 — a projection of the continuous-time autobidding dynamics (3) ε-simulates any system of the class (4) under Assumption 3.1
-- statement:
--   **Theorem 3.7.** Let $\Sigma$ be a system of the class (4), $dx_i/dt = \langle A_{i,:}, x\rangle + h_i(x_i)$, satisfying Assumption 3.1 in the normalized box $[1.1, 1.9]^d$ (each $h_i$ continuous on $[1.1,1.9]$ and differentiable almost everywhere there with $|h_i'| \le L$; for some $\varepsilon_0 > 0$, every solution of every vector field within $\varepsilon_0$ of $F$ on the box, started in the set $X_0$, stays in the box). For every $\varepsilon > 0$ there are an autobidding system (finitely many autobidders, finitely many items with reserve prices, finitely many single-bidder reserve-price continua), a projection onto $d$ of its autobidders and, for each $x_0 \in X_0$, an initial multiplier profile whose projection is $x_0$, such that a solution of (3) from that profile exists on $[0,\infty)$ and the projection of every such solution $\varepsilon$-simulates $\Sigma$ (Definition 3.6): $\|F(x(t)) - \tfrac{d}{dt}x(t)\| \le \varepsilon$ for all $t \ge 0$, where $x(t)$ is the projected multiplier vector.
--
--   Differences from the source:
--   - generalization: h_i continuous (on ℝ), differentiable almost everywhere with |h_i′| ≤ L → h_i continuous on [1.1, 1.9], differentiable almost everywhere there with |h_i′| ≤ L almost everywhere; nothing about h_i outside the box; reason: the values of h_i outside the box never enter (orbits and the ε₀-closeness live on the box), so the statement specializes to the printed hypotheses
--   - reading: Assumption 3.1: orbits in [−B, B]^d, wlog [1.1, 1.9]^d, robust under every F̂ with ‖F − F̂‖ ≤ ε on [−B, B]^d for ε small → `Assumption31 A h L X₀`: ∃ ε₀ > 0, ∀ F̂ with ‖F(x) − F̂(x)‖ ≤ ε₀ on [1.1, 1.9]^d, every forward solution of F̂ from X₀ stays in [1.1, 1.9]^d; reason: the paper's normalization 'without any loss of generality'; the bounded orbits are those from the initial set X₀, a parameter; F̂ ranges over all vector fields as printed; the robustness is used as printed (see MODERATION_NOTES for the proof's use of it)
--   - reading: 'there exists an autobidding system such that a projection of the dynamics induced by (3) ε-simulates Σ' → ∀ ε > 0 ∃ system, projection ι and initial profiles M₀(x₀) with projection x₀ (x₀ ∈ X₀) such that a solution of (3) from M₀(x₀) exists and every solution ε-simulates Σ; reason: ε is free in the printed statement and the proof makes it arbitrary; (3) has a discontinuous right-hand side, so existence is asserted to keep the conclusion from being vacuous
--   - encoding: autobidding system; norm in Definition 3.6 → a `System n` (finite instance with reserves and finitely many continua, Remarks 2.1–2.2); the sup norm on ℝ^d; reason: Lean conventions; all norms on ℝ^d are equivalent and ε, ε₀ are quantified
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Theorem 3.7, p. 13 (PDF 15); proof pp. 38–39 (PDF 40–41)

import Mathlib
import Definitions.hex_31.hex_67.Def_ChaosAutobid_Sim

namespace ChaosAutobid

open scoped NNReal

/-- **Theorem 3.7** (arXiv:2602.09118v1, p. 13, PDF 15; proof pp. 38–39, PDF 40–41): consider any
continuous dynamical system `Σ` of the form (4), `dx_i/dt = ⟨A_{i,:}, x⟩ + h_i(x_i)`, satisfying
Assumption 3.1 (in normalized coordinates, with derivative bound `L` and initial states `X₀`).
For every `ε > 0` there is an autobidding system (finitely many autobidders, finitely many items
with reserve prices and finitely many single-bidder reserve-price continua), a projection
`ι : [d] ↪ [n]` onto a subset of its autobidders and an initial multiplier profile `M₀(x₀)` for each
`x₀ ∈ X₀`, whose projection is `x₀`, such that a solution of (3) from `M₀(x₀)` exists on `[0, ∞)`
and the projection of every such solution `ε`-simulates `Σ` (Definition 3.6). -/
theorem theorem_3_7 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ → ℝ) (L : ℝ≥0)
    (X₀ : Set (Fin d → ℝ)) (hA : Assumption31 A h L X₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (S : System n) (ι : Fin d ↪ Fin n) (M₀ : (Fin d → ℝ) → (Fin n → ℝ)),
      ∀ x₀ ∈ X₀, (fun i => M₀ x₀ (ι i)) = x₀ ∧
        (∃ m : ℝ → Fin n → ℝ, m 0 = M₀ x₀ ∧ S.IsSolution m) ∧
        ∀ m : ℝ → Fin n → ℝ, m 0 = M₀ x₀ → S.IsSolution m →
          EpsSimulates (field4 A h) S ι ε m := by sorry

end ChaosAutobid
