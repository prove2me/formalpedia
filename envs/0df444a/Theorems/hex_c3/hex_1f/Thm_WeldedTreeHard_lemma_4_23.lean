-- Prove2me | Theorems.hex_c3.hex_1f.Thm_WeldedTreeHard_lemma_4_23
-- name    : WeldedTreeHard.lemma_4_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:01.712409+00:00
-- url     : https://prove2.me/theorems/c31f9546-9780-5c41-b76b-7eccee02cda0
-- title:
--   Lemma 4.23 — estimate for type (iv): ‖p̃C_edg ζ_b − ζ′_b‖² ≤ 4δ‖ζ_b‖² with c′⊥ = c_1, c′_1 = c⊥
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   For every assignment group $b=\{D_\perp,D_1\}\in B_{\widetilde{pC}_{edg},a,j}$ of type (iv) ($j\in[0,T]$) and coefficients $c_\perp,c_1\in\mathbb C$, with $\zeta_b=|a\rangle(c_\perp|g_{D_\perp}\rangle+c_1|g_{D_1}\rangle)$ and $\zeta'_b=|a\rangle(c_1|g_{D_\perp}\rangle+c_\perp|g_{D_1}\rangle)$: $\|\widetilde{pC}_{edg}\zeta_b-\zeta'_b\|^2\le4\delta\|\zeta_b\|^2$. (The compatibility assumptions (77)-(78) are not hypotheses.)
--
--   Differences from the source:
--   - reading: C^out "forms a valid instance which can be created using c̃pWT" (p. 32) → the logical graph of C^out ∪ {ρ} is a forest (in ValidDesc); reason: the only property the proofs use (proof of Lemma 4.17, p. 33, via Lemma 4.7); "can be created" is not otherwise defined
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: color sequences τβ, maps ϕ : H → V_n ∪ {⊥}, locations of 𝒫 = (([0,M]∖{r})×{o}) ∪ (H×{i}) → lists with τβ = τ ++ [β]; ϕ as a map ↥H → Option (Fin |V_n|) used through a total function (⊥ off H); locations Sum.inl u / Sum.inr τ; P as its set of pairs; reason: a change of representation; same objects
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 4.23 (Estimate for type (iv)), p. 40

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 4.23** (Estimate for type (iv); Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.23, p. 40). Fix some
assignment group `b = {D_⊥, D_1} ∈ B_{p̃C_edg,a,j}` of type (iv) and coefficients `c_⊥, c_1 ∈ ℂ`. Then letting
`ζ_b, ζ'_b` be the states from (90), with `c'_⊥ = c_1` and `c'_1 = c_⊥`, `‖p̃C_edg ζ_b − ζ'_b‖² ≤ 4δ ‖ζ_b‖²`.

**Formalization Note.** `ζ_b = |a⟩(c_⊥ |g_{D_⊥}⟩ + c_1 |g_{D_1}⟩)`, `ζ'_b = |a⟩(c_1 |g_{D_⊥}⟩ + c_⊥ |g_{D_1}⟩)`; the
compatibility assumptions (77)–(78) are not hypotheses. `j ∈ [0, T]`, any algorithm basis state `a`.
Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem lemma_4_23 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (a : QReg n × W) (j : ℕ) (hj : j ≤ (numSteps q))
    (D : Desc (n / 2) G) (τ : List (Fin 3))
    (hg : IsGroup (n / 2) G ρ σ (numSteps q) .edge a j (.inE D τ)) (c₀ c₁ : ℂ) :
    let D₁ := (AGroup.inE D τ).ext (n / 2) G a .one
    ‖primOpA (n / 2) G W .edge
          (ketTensor (WeldedPath.ket a) (c₀ • gVec (n / 2) G ρ σ D + c₁ • gVec (n / 2) G ρ σ D₁)) -
        ketTensor (WeldedPath.ket a) (c₁ • gVec (n / 2) G ρ σ D + c₀ • gVec (n / 2) G ρ σ D₁)‖ ^ 2 ≤
      4 * deltaT n (numSteps q) *
        ‖ketTensor (WeldedPath.ket a) (c₀ • gVec (n / 2) G ρ σ D + c₁ • gVec (n / 2) G ρ σ D₁)‖ ^ 2 := by sorry

end WeldedTreeHard
