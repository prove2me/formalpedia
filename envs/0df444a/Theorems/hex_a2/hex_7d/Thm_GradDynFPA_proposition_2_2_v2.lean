-- Prove2me | Theorems.hex_a2.hex_7d.Thm_GradDynFPA_proposition_2_2_v2
-- name    : GradDynFPA.proposition_2_2_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T16:49:39.330758+00:00
-- url     : https://prove2.me/theorems/a27d75bc-0558-5d90-88b1-9628854c6257
-- title:
--   Proposition 2.2 — a block-separable tangential potential bounds the time average of q under online gradient ascent
-- statement:
--   Let $N = N_* \cup \bigcup_{\beta \in I} N_\beta$ be a partition of the players. For each block let $h_\beta : \times_{i \in N_\beta}\mathbb R^{A_i} \to \mathbb R$ be tangential and Lipschitz-differentiable on $\times_{i \in N_\beta} X_i$ with Lipschitz modulus $L_\beta \ge 0$ of $\nabla h_\beta$ and $\|\nabla h_\beta\| \le G_\beta$ there; let $G_i \ge \|\nabla_i u_i\|$ on $X$; let $q : X \to \mathbb R$ be any function and $\gamma \in \mathbb R$, and suppose $h(x) = \sum_\beta h_\beta(x_{N_\beta})$ satisfies (5): $\gamma + \sum_i \langle \nabla_i h(x), \nabla_i u_i(x)\rangle \ge q(x)$ for all $x \in X$. Then for every $T \ge 1$ and every run in which the players of $N_*$ choose mixed strategies arbitrarily and the players of each $N_\beta$ run online gradient ascent with the same positive non-increasing step sizes $(\eta_{\beta t})_{t \le T}$,
--   $$\frac1T\sum_{t=1}^T q(x^t) \le \gamma + \sum_{\beta \in I}\frac1T\Big(\frac{1}{\eta_{\beta T}} + \sum_{t=1}^T \eta_{\beta t}\Big)\Big(2|N_\beta|G_\beta + 2L_\beta\Big(\sum_{i \in N_\beta} G_i\Big)^2\Big). \qquad (6)$$
--
--   Differences from the source:
--   - reading: h(x) = ∑_{α∈I} h(x_{N_α}) and the constants N_α, G_h, L_h in (6)/(12) → h = ∑_β h_β(x_{N_β}); |N_β| the block's cardinality; G_β ≥ ‖∇h_β‖ on ×_{i∈N_β} Xᵢ and L_β a Lipschitz modulus of ∇h_β, per block; reason: the unsubscripted h, G_h, L_h are the block functions' constants of Proposition 2.1 (p. 9) applied to each block
--   - encoding: Gᵢ ≥ 0 any bound on ‖∇ᵢuᵢ‖ (Proposition 2.1, p. 9) → Gᵢ ≥ ‖∇ᵢuᵢ(x)‖ for all x ∈ X, ambient gradient (3); reason: the gradient used in the update; Gᵢ ≥ 0 follows
--   - encoding: a partition N = N* ∪ ⋃_{α∈I} N_α for some index set I → blk : ι → Option I with I finite (none = N*); reason: the player set is finite, so only finitely many blocks are non-empty; an empty block contributes 0 to the bound
--   - encoding: non-increasing step sizes (p. 7) → positive and non-increasing on t = 1, …, T; reason: 1/η_T appears in every bound, so positivity is implicit; only the T periods enter
--   - encoding: players outside the learning blocks choose mixed strategies arbitrarily, the first iterate is arbitrary → the statement quantifies over every sequence of profiles in X satisfying the OGA recursion for the learners on t = 1, …, T; reason: covers adaptive play of the other players and every initial point
--   - encoding: potentials $h : \times_i\Delta(A_i)\to\mathbb R$ with gradient $\nabla h$ (Definition 6) → real functions on the ambient space, differentiable at every point of the simplex (product), with the ambient gradient computed from the Fréchet derivative; reason: Definition 6 presupposes differentiability; every potential of the paper is a polynomial on the ambient space and the paper computes its ambient partial derivatives
--   - encoding: $L_h$ "the Lipschitz modulus of $\nabla h$" (p. 10) → an explicit hypothesis $L_\beta \ge 0$ for every block; reason: a Lipschitz modulus is non-negative, but when a block's product of simplices is a single point the Lipschitz inequality alone holds for every real $L_\beta$, including negative ones, which makes the right-hand side of (6) negative
--
--   **Formalization Note.** This statement supersedes `GradDynFPA.proposition_2_2`, which omitted $L_\beta \ge 0$ and was disproved by exactly that degenerate case (one player, one action, $L_\beta=-1$). Nothing else is changed.
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Proposition 2.2, p. 10 (PDF 10); Proposition 2.1, p. 9

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun

/-!
# Proposition 2.2 — time-average bound from a block-separable tangential potential

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Proposition 2.2, p. 10 (PDF 10).
-/

namespace GradDynFPA

open Finset

/-- **Proposition 2.2** (arXiv:2606.05108v1, p. 10). Let `N = N* ∪ ⋃_{β ∈ I} N_β` be a partition of
the players (`blk i = some β` iff `i ∈ N_β`, `blk i = none` iff `i ∈ N*`). Let
`h_β : ×_{i ∈ N_β} Xᵢ → ℝ` be tangential with Lipschitz modulus `L_β` of `∇h_β` and gradient bound
`‖∇h_β‖ ≤ G_β` on its domain, let `Gᵢ` bound `‖∇ᵢuᵢ‖` on `X`, let `q : X → ℝ` be any function and
`γ ∈ ℝ`, and suppose `h(x) = ∑_β h_β(x_{N_β})` satisfies (5):
`γ + ∑ᵢ ⟨∇ᵢh(x), ∇ᵢuᵢ(x)⟩ ≥ q(x)` for all `x ∈ X`. Then for every `T ≥ 1` and every run in which the
players of `N*` choose their mixed strategies arbitrarily and each block `N_β` runs online
gradient ascent with the same positive non-increasing step sizes `(η_{βt})_{t ≤ T}`,
`(1/T) ∑_{t=1}^T q(xᵗ) ≤ γ + ∑_β (1/T)(1/η_{βT} + ∑_{t=1}^T η_{βt})(2|N_β| G_β + 2 L_β (∑_{i ∈ N_β} Gᵢ)²)`,
which is (6). 

The Lipschitz moduli are non-negative (`0 ≤ L_β`), as a Lipschitz modulus is in the source. This
hypothesis is what distinguishes this statement from the superseded `GradDynFPA.proposition_2_2`. -/
theorem proposition_2_2_v2 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ)
    {I : Type*} [Fintype I] [DecidableEq I] (blk : ι → Option I)
    (hb : (β : I) → Profile (fun i : {i // blk i = some β} => A i.1) → ℝ)
    (Gh Lh : I → ℝ) (G : ι → ℝ) (q : Profile A → ℝ) (γ : ℝ)
    (htan : ∀ β, IsTangentialP (hb β))
    (hlip : ∀ β, IsLipDiffP (hb β) (Lh β))
    (hLh : ∀ β, 0 ≤ Lh β)
    (hGh : ∀ β, ∀ y ∈ mixedProfiles (fun i : {i // blk i = some β} => A i.1),
      pl2 (pgrad (hb β) y) ≤ Gh β)
    (hG : ∀ i, ∀ x ∈ mixedProfiles A, l2 (utilGrad u i x) ≤ G i)
    (hLyap : ∀ x ∈ mixedProfiles A,
      q x ≤ γ + rate u (fun z => ∑ β, hb β (fun i => z i.1)) x)
    (T : ℕ) (hT : 1 ≤ T) (η : I → ℕ → ℝ) (x : ℕ → Profile A)
    (hrun : IsOGARun u blk η T x) :
    (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, q (x t) ≤
      γ + ∑ β, (1 / (T : ℝ)) * (1 / η β T + ∑ t ∈ Icc 1 T, η β t) *
        (2 * ((univ.filter (fun i => blk i = some β)).card : ℝ) * Gh β +
          2 * Lh β * (∑ i ∈ univ.filter (fun i => blk i = some β), G i) ^ 2) := by sorry

end GradDynFPA
