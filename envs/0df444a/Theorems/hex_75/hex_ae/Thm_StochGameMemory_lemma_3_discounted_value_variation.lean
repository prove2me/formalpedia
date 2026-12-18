-- Prove2me | Theorems.hex_75.hex_ae.Thm_StochGameMemory_lemma_3_discounted_value_variation
-- name    : StochGameMemory.lemma_3_discounted_value_variation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:27.872869+00:00
-- url     : https://prove2.me/theorems/75ae441d-a415-5bba-9fa9-6b10788eba32
-- title:
--   Lemma 3 — ‖v_{λ(s)} − v_{λ(s′)}‖ ≤ ε(γ−1)/ln s − ε(γ−1)/ln s′ for s′ ≥ s ≥ M₁
-- statement:
--   **Lemma 3** (p. 13, PDF 14). Let $0\le r\le1$, $0<\varepsilon<1/4$, $\gamma=1+\varepsilon/9$ and $\lambda(s)=1/(s\ln^2s)$. There is a constant $M_1>0$ such that for all $s'\ge s\ge M_1$,
--   $$\|v_{\lambda(s)}-v_{\lambda(s')}\|\le\frac{\varepsilon(\gamma-1)}{\ln s}-\frac{\varepsilon(\gamma-1)}{\ln s'}=\frac{\varepsilon^2/9}{\ln s}-\frac{\varepsilon^2/9}{\ln s'},$$
--   where $\|u\|=\max_{z}|u(z)|$ (inequality (11)).
--
--   Differences from the source:
--   - encoding: ‖v_{λ(s)} − v_{λ(s′)}‖ with ‖u‖ = max_z |u(z)|; the equality ε(γ−1)/ln s − … = (ε²/9)/ln s − … → a bound on |v_{λ(s)}(z) − v_{λ(s′)}(z)| for every z, and the separate conjunct ε(γ − 1) = ε²/9; reason: equivalent for finite Z; the printed equality of the two right-hand sides is exactly ε(γ−1) = ε²/9
--   - reading: v_λ, the value of the λ-discounted game (Shapley [29]) → discValue: the fixed point of the Shapley operator (local matrix-game values, published IsMatVal); reason: Shapley [29], the paper's citation for v_λ: for 0 < λ ≤ 1 the value is the unique fixed point (published shapley_fixed_point)
--   - encoding: finite state and action sets Z, I, J → Fintype with Nonempty Z, I, J; reason: a game has a state and actions for both players; mixed actions in Δ(I) exist only for nonempty I
-- source:
--   Hansen, Ibsen-Jensen and Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Lemma 3, p. 13 (PDF 14)

import Mathlib
import Definitions.hex_a9.hex_8b.Def_StochGameMemory_SigmaEML

namespace StochGameMemory

/-- **Lemma 3** (arXiv:2505.02623v1, p. 13, PDF 14). Let `0 ≤ r ≤ 1`, `0 < ε < 1/4`,
`γ = 1 + ε/9` and `λ(s) = 1/(s ln² s)`. There is a constant `M₁ > 0` such that for all
`s' ≥ s ≥ M₁`, `‖v_{λ(s)} − v_{λ(s')}‖ ≤ ε(γ − 1)/ln s − ε(γ − 1)/ln s'` (sup norm over states),
and `ε(γ − 1) = ε²/9` (inequality (11)). -/
theorem lemma_3_discounted_value_variation
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (hr : ∀ z a b, 0 ≤ Γ.r z a b ∧ Γ.r z a b ≤ 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    (∃ M₁ : ℝ, 0 < M₁ ∧ ∀ s s' : ℝ, M₁ ≤ s → s ≤ s' → ∀ z : Z,
      |Γ.discValue (lamLog s) z - Γ.discValue (lamLog s') z| ≤
        ε * (gammaEps ε - 1) / Real.log s - ε * (gammaEps ε - 1) / Real.log s') ∧
    ε * (gammaEps ε - 1) = ε ^ 2 / 9 := by sorry

end StochGameMemory
