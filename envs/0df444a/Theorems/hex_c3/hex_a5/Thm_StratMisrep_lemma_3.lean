-- Prove2me | Theorems.hex_c3.hex_a5.Thm_StratMisrep_lemma_3
-- name    : StratMisrep.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:44.284485+00:00
-- url     : https://prove2.me/theorems/c3a52b76-acb8-5368-b823-bf43948e2c74
-- title:
--   Lemma 3 — symmetric mechanisms suffice (corrected: every implementable profile is dominated by a symmetric one)
-- statement:
--   For every $\alpha \in [0,1]$, every profile $(\mathbf Q, \mathbf U)$ with monotone $\mathbf Q$ that is implementable by a non-coordination mechanism is weakly dominated in $\mathrm{Obj}_\alpha$ by a symmetric implementable profile (the same monotone $Q_0$ and the same $U_0$ for every agent). In particular, whenever an optimal mechanism exists, a symmetric one is optimal.
--
--   Differences from the source:
--   - correction: The optimal mechanism is symmetric for any α ∈ [0, 1] → every implementable profile with monotone allocations is weakly dominated in Obj_α by a symmetric implementable profile; reason: read as 'every optimal mechanism is symmetric' the statement is false at α = 1: the objective ignores utilities, so the efficient Q with agent 1's utility from formula (2) at u̲₁ = Q(θ̲) and agent 2's at u̲₂ < Q(θ̲) (implementable by Proposition 2) is an asymmetric optimum; the proof (p. 27) shows the domination
--   - reading: mechanisms (all allocation rules) → profiles with monotone allocations; reason: monotone allocations are without loss (Lemma 1, quoted from Li and Qiu 2025, p. 9) and Lemma 2, used in the proof, concerns monotone Q
--   - encoding: direct non-coordination mechanism (s̃, y), expectations over θ₋ᵢ → measurable deterministic recommendations s̃ᵢ : Θ → ℝ₊ and a measurable X-valued allocation rule; E_{θ₋ᵢ} as the integral over the profile law Fⁿ with coordinate i replaced; reason: the definition on pp. 7–8; measurability is what makes the expectations defined; the i-th draw integrates out against a probability measure
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Lemma 3, p. 10 (proof p. 27)

import Mathlib
import Definitions.hex_01.hex_60.Def_StratMisrep_Mechanism
import Definitions.hex_c8.hex_d3.Def_StratMisrep_objN

namespace StratMisrep

/-- **Lemma 3** (arXiv:2603.04173v1, Lemma 3, p. 10; corrected: symmetric domination). For every
`α ∈ [0, 1]`, every profile `(𝐐, 𝐔)` with monotone `𝐐` that is implementable by a
non-coordination mechanism is weakly dominated in `Obj_α` by a symmetric implementable profile
(the same monotone `Q₀`, `U₀` for every agent). Hence an optimal mechanism, when one exists, can be
taken symmetric.

**Formalization Note** The printed "the optimal mechanism is symmetric" is false read as "every
optimal mechanism is symmetric": at `α = 1` the objective ignores utilities, so the efficient
allocation with agent 1's utility from formula (2) at `u̲₁ = Q(θ̲)` and agent 2's at
`u̲₂ < Q(θ̲)` is an asymmetric optimum. The statement is what the proof (p. 27) establishes. -/
theorem lemma_3 (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (Q U : Fin n → ℝ → ℝ)
    (hQ : ∀ i, MonotoneOn (Q i) (Set.Icc D.lo D.hi)) (himp : Implementable D η k Q U) :
    ∃ Q0 U0 : ℝ → ℝ, MonotoneOn Q0 (Set.Icc D.lo D.hi) ∧
      Implementable D η k (fun _ : Fin n => Q0) (fun _ : Fin n => U0) ∧
      objN D α Q U ≤ objN D α (fun _ : Fin n => Q0) (fun _ : Fin n => U0) := by sorry

end StratMisrep
