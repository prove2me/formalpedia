-- Prove2me | Theorems.hex_c6.hex_97.Thm_GradDynFPA_theorem_3_2
-- name    : GradDynFPA.theorem_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:25.465266+00:00
-- url     : https://prove2.me/theorems/c69742d7-ba59-52b6-b7d2-13ec7afa0879
-- title:
--   Theorem 3.2 — the potentials of an IEPP run assemble into one Lyapunov function, so eliminated actions vanish in time average
-- statement:
--   Let $\Gamma$ be a finite normal-form game and let Algorithm 1 (IEPP) run for $K$ iterations: $A^0_i = A_i$; at iteration $\ell < K$, $h^\ell : \times_i \mathbb R^{A^\ell_i} \to \mathbb R$ eliminates $(A'^\ell_i)_i$, $A'^\ell_i \subseteq A^\ell_i$, via a potential proof (Definition 7) in the subgame $\Gamma^\ell = (N, (A^\ell_i), (u_i|))$, and $A^{\ell+1}_i = A^\ell_i \setminus A'^\ell_i$. Suppose every $h^\ell$ extends to $\hat h^\ell : \times_i \mathbb R^{A_i} \to \mathbb R$ ($\hat h^\ell(\phi(y)) = h^\ell(y)$ for $y \in \times_i\Delta(A^\ell_i)$, $\phi$ the zero padding of Remark 1) which is tangential and Lipschitz-differentiable on $X = \times_i \Delta(A_i)$ and satisfies $\partial \hat h^\ell(x)/\partial x_i(a_i) = 0$ for all $a_i \in A_i \setminus A^\ell_i$ at the points $x$ of $\times_i \Delta(A^\ell_i)$. Then:
--
--   1. there are $\epsilon(0), \dots, \epsilon(K-1) > 0$ such that for every $x \in X$
--   $$\sum_{\ell=0}^{K-1}\sum_i \big\langle \epsilon(\ell)\nabla_i \hat h^\ell(x), \nabla_i u_i(x)\big\rangle \ \ge\ \sum_{a \in A}\Big(\prod_j x_j(a_j)\Big)\mathbb I[\exists i, a_i \notin A^K_i];$$
--   2. consequently there is a constant $C$ such that, whenever all players run online gradient ascent with one common positive non-increasing step-size sequence $(\eta_t)$ (arbitrary initial points), for every $T \ge 1$ the time-average distribution satisfies $\sum_a \sigma(a)\,\mathbb I[\exists i, a_i \notin A^K_i] \le C\big(\frac{1}{T\eta_T} + \frac1T\sum_{t \le T}\eta_t\big)$; this vanishes as $T \to \infty$ whenever $1/\eta_T$ and $\sum_t \eta_t$ are $o(T)$.
--
--   Differences from the source:
--   - generalization: ∂ĥˡ(x)/∂xᵢ(aᵢ) = 0 for aᵢ ∈ Aᵢ \ Aˡᵢ (no domain stated) → the partials vanish at the points x of the product of subsimplices ×ᵢ Δ(Aˡᵢ) only; reason: the proof uses the condition only at the point x⁰ of the subsimplex (Lemma D.2, p. 35; D.4, p. 37: "whenever yᵢ(aᵢ) = 0"); the weaker hypothesis makes the theorem apply to more extensions, and Observation 1 and Proposition 4.3 satisfy only this form
--   - reading: (ii) "if all players implement online gradient ascent with suitably decreasing step sizes … vanishing probability" → one common positive non-increasing step-size sequence for all players and the explicit bound C(1/(Tη_T) + (1/T)∑_{t≤T} η_t), C independent of T, the step sizes and the run; reason: the assembled potential ∑ε(ℓ)ĥˡ need not be separable and Proposition 3.1 needs a common step size within a block; the bound (proof, p. 36, via Proposition 2.2) vanishes exactly under 1/η_T, ∑η_t = o(T)
--   - encoding: Algorithm 1 ("while able to repeat") produces A⁰ ⊇ A¹ ⊇ ⋯ ⊇ Aᴷ and (hˡ)_{ℓ<K} → a run is data (K, Aˡᵢ, A'ˡᵢ, hˡ on the subgame profiles, ĥˡ) satisfying lines 2, 4 and 5 for every ℓ < K; reason: the theorem is about every finite run; the stopping rule plays no role
--   - encoding: hˡ : ×ᵢ Δ(Aˡᵢ) → ℝ extends to ĥˡ : ×ᵢ Δ(Aᵢ) → ℝ (Remark 1) → ĥˡ(pad y) = hˡ(y) for every y in the subgame's product of simplices; reason: Remark 1's embedding φ is the zero padding
--   - encoding: potentials $h : \times_i\Delta(A_i)\to\mathbb R$ with gradient $\nabla h$ (Definition 6) → real functions on the ambient space, differentiable at every point of the simplex (product), with the ambient gradient computed from the Fréchet derivative; reason: Definition 6 presupposes differentiability; every potential of the paper is a polynomial on the ambient space and the paper computes its ambient partial derivatives
--   - encoding: non-increasing step sizes (p. 7) → positive and non-increasing on t = 1, …, T; reason: 1/η_T appears in every bound, so positivity is implicit; only the T periods enter
--   - encoding: players outside the learning blocks choose mixed strategies arbitrarily, the first iterate is arbitrary → the statement quantifies over every sequence of profiles in X satisfying the OGA recursion for the learners on t = 1, …, T; reason: covers adaptive play of the other players and every initial point
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Theorem 3.2, p. 14 (PDF 14); Algorithm 1, p. 14; Remark 1, pp. 14–15; proof in Appendix D.2, pp. 33–36

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun

/-!
# Theorem 3.2 — the potentials of an IEPP run assemble into one Lyapunov function

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Theorem 3.2, p. 14 (PDF 14); Algorithm 1 (IEPP),
p. 14; Remark 1, pp. 14–15; proof in Appendix D.2, pp. 33–36.

A run of Algorithm 1 with `K` iterations is recorded as data: the action sets `Aˡᵢ = S l i`
(`l = 0, …, K`), the eliminated sets `A'ˡᵢ = E l i`, the potentials `hˡ` on the subgame profiles
`×ᵢ ℝ^{Aˡᵢ}`, and their extensions `ĥˡ = hh l` to `×ᵢ ℝ^{Aᵢ}`.
-/

namespace GradDynFPA

open Finset

/-- **Theorem 3.2** (arXiv:2606.05108v1, p. 14). Let Algorithm 1 run for `K` iterations on a finite
normal-form game: `A⁰ᵢ = Aᵢ`; at iteration `l < K`, `hˡ` eliminates `(A'ˡᵢ)ᵢ` (`A'ˡᵢ ⊆ Aˡᵢ`) via a
potential proof in the subgame `Γˡ = (N, (Aˡᵢ), (uᵢ restricted))` (Definition 7), and
`Aˡ⁺¹ᵢ = Aˡᵢ \ A'ˡᵢ`. Suppose each `hˡ` extends (`ĥˡ(φ(y)) = hˡ(y)` on `×ᵢ Δ(Aˡᵢ)`, `φ` the zero
padding) to a tangential, Lipschitz-differentiable `ĥˡ` on `×ᵢ Δ(Aᵢ)` with
`∂ĥˡ(x)/∂xᵢ(aᵢ) = 0` for `aᵢ ∈ Aᵢ \ Aˡᵢ` at the points of `×ᵢ Δ(Aˡᵢ)`. Then
1. there are `ε(0), …, ε(K − 1) > 0` with, for every `x ∈ ×ᵢ Δ(Aᵢ)`,
   `∑_{l<K} ∑ᵢ ⟨ε(l) ∇ᵢĥˡ(x), ∇ᵢuᵢ(x)⟩ ≥ ∑_a (∏ⱼ xⱼ(aⱼ)) 𝕀[∃ i, aᵢ ∉ Aᴷᵢ]`;
2. as a consequence there is a constant `C` such that, whenever all players run online gradient
   ascent with one common positive non-increasing step-size sequence `(ηₜ)`, for every `T ≥ 1` the
   time-average distribution gives the outcomes with some `aᵢ ∈ Aᵢ \ Aᴷᵢ` probability at most
   `C (1/(T η_T) + (1/T) ∑_{t ≤ T} ηₜ)`; this vanishes as `T → ∞` when `1/η_T`, `∑ₜ ηₜ = o(T)`. -/
theorem theorem_3_2 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ)
    (K : ℕ) (S E : ℕ → ∀ i, Finset (A i))
    (h : (l : ℕ) → Profile (fun i => {a // a ∈ S l i}) → ℝ)
    (hh : ℕ → Profile A → ℝ)
    (hS0 : ∀ i, S 0 i = univ)
    (hES : ∀ l < K, ∀ i, E l i ⊆ S l i)
    (hSucc : ∀ l < K, ∀ i, S (l + 1) i = S l i \ E l i)
    (helim : ∀ l < K, EliminatesViaPotential (subUtil u (S l))
      (fun i => univ.filter (fun b : {a // a ∈ S l i} => b.1 ∈ E l i)) (h l))
    (hext : ∀ l < K, ∀ y ∈ mixedProfiles (fun i => {a // a ∈ S l i}),
      hh l (pad (S l) y) = h l y)
    (htan : ∀ l < K, IsTangentialP (hh l))
    (hlip : ∀ l < K, LipschitzDifferentiableP (hh l))
    (hzero : ∀ l < K, ∀ x ∈ mixedProfiles A, (∀ i, ∀ a ∉ S l i, x i a = 0) →
      ∀ i, ∀ a ∉ S l i, pgrad (hh l) x i a = 0) :
    (∃ ε : ℕ → ℝ, (∀ l < K, 0 < ε l) ∧ ∀ x ∈ mixedProfiles A,
      elimMass (fun i => univ \ S K i) x ≤
        ∑ l ∈ range K, ∑ i, ∑ a, (ε l * pgrad (hh l) x i a) * utilGrad u i x a) ∧
    (∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ (η : Unit → ℕ → ℝ) (x : ℕ → Profile A),
      IsOGARun u (fun _ => some ()) η T x →
        ∑ a : (∀ j, A j), timeAvg x T a * (if ∃ i, a i ∉ S K i then 1 else 0) ≤
          C * (1 / ((T : ℝ) * η () T) + (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, η () t)) := by sorry

end GradDynFPA
