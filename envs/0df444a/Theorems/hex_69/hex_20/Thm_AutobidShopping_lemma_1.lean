-- Prove2me | Theorems.hex_69.hex_20.Thm_AutobidShopping_lemma_1
-- name    : AutobidShopping.lemma_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:07.650698+00:00
-- url     : https://prove2.me/theorems/69205d0b-f89d-5678-94a1-b4ff816bd26f
-- title:
--   Lemma 1 — the limit of smoothed equilibria is an autobidding equilibrium
-- statement:
--   Let $\varepsilon_t>0$ with $\varepsilon_t\to0$, and for each $t$ let $\alpha^{(t)}$ be a smoothed autobidding equilibrium at noise level $\varepsilon_t$ (cap $A$, payment rule $M$). If $\alpha^{(t)}\to\alpha^*$ and the induced allocation laws converge pointwise, $\pi^{(\varepsilon_t)}(\alpha^{(t)})(a)\to\pi^*(a)$ for every ranking $a$, then $(\alpha^*,\pi^*)$ is an autobidding equilibrium (Definition 1) with bids $b^*=\alpha^*v$.
--
--   Differences from the source:
--   - encoding: bidders [n], items [m], ranks 1..nm; Ω = the permutations of the nm items; π a probability distribution over Ω → 0-based Fin n, Fin m and ranks Fin (n*m); Alloc n m = Fin (n*m) ≃ Fin n × Fin m; π : Alloc n m → ℝ with π ≥ 0 and Σ π = 1; reason: Lean convention; the same objects (Ω is finite, so a distribution is a nonnegative weight function summing to 1)
--   - generalization: n, m, K ≥ 1 and implicitly K ≤ nm (a(k) is only defined for k ≤ nm) → any n, m, K ∈ ℕ; the click-through rate of a rank beyond K is 0 (ctr); reason: for n, m, K ≥ 1 and K ≤ nm the model is exactly the paper's; the extra instances are degenerate (no bidders or items, unusable slots)
--   - reading: c_1 ≥ ⋯ ≥ c_K with c_1 ≤ 1 (WLOG, p. 5); c_K ≥ 0 left implicit → Antitone c and 0 ≤ c_k ≤ 1 for every k (IsInstance); reason: click-through rates are nonnegative; Lemma 2's layered sums use c_k − c_{k+1} ≥ 0 with c_{K+1} = 0; with monotonicity this is c_1 ≤ 1 and c_K ≥ 0
--   - generalization: the cap A is 'a sufficiently large number relative to the instance parameters' (p. 8) → every cap A (A ≥ 1 where existence is claimed); reason: the arguments never use the size of A; every sufficiently large cap is covered
--   - encoding: E_ξ over ξ ∼ U[0,ε]^{nm}; the valid allocation under b̃ is unique with probability 1 → (ε^{nm})⁻¹ ∫ over the box [0,ε]^{nm} (Lebesgue measure), with the valid allocation sortedAlloc b̃ chosen by a fixed deterministic tie-break; reason: ties lie on finitely many hyperplanes, a null set (pp. 9–10), so the tie-break changes no expectation
--   - generalization: (α*, π*) 'defined above' (p. 11): limits along a subsequence of the smoothed equilibria given by Theorem 2 for a sequence ε_t → 0 → any sequence ε_t > 0, ε_t → 0, any smoothed equilibria α^(t) at ε_t with α^(t) → α* and induced laws converging pointwise to π*; reason: the construction on p. 11 is one such sequence; the lemma's proof uses only these convergence properties
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Lemma 1, p. 12

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_cf.hex_53.Def_AutobidShopping_Equilibrium
import Definitions.hex_b1.hex_89.Def_AutobidShopping_Smoothed

namespace AutobidShopping

open Filter Topology

/-- **Lemma 1** (Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored
Shopping, arXiv:2602.21966v2, Lemma 1, p. 12). `(α*, π*)` defined above is an autobidding
equilibrium: if `ε_t > 0`, `ε_t → 0`, each `α(ε_t)` is a smoothed autobidding equilibrium at
noise level `ε_t`, `α(ε_t) → α*`, and the induced allocation laws converge pointwise,
`π^(ε_t)(α(ε_t))(a) → π*(a)` for every ranking `a`, then `(α*, π*)` is an autobidding
equilibrium (Definition 1) with bids `b* = α* v`.

**Formalization Note.** "Defined above" (p. 11) is the limit of a convergent (sub)sequence of
smoothed equilibria and of their induced laws; the statement assumes the convergence of the
sequence itself, for every such sequence (extracting the subsequence is part of the proof of
Theorem 1, not of the lemma). Every instance, cap `A` and payment rule. -/
theorem lemma_1 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (A : ℝ) (M : Mechanism) (eps : ℕ → ℝ) (heps_pos : ∀ t, 0 < eps t)
    (heps : Tendsto eps atTop (𝓝 0)) (αs : ℕ → Fin n → ℝ)
    (hαs : ∀ t, IsSmoothedEq v c A M (eps t) (αs t)) (αstar : Fin n → ℝ)
    (hαlim : Tendsto αs atTop (𝓝 αstar)) (πstar : Alloc n m → ℝ)
    (hπlim : ∀ a, Tendsto (fun t => inducedLaw v (eps t) (αs t) a) atTop (𝓝 (πstar a))) :
    IsAutobidEq v c A M αstar πstar := by sorry

end AutobidShopping
