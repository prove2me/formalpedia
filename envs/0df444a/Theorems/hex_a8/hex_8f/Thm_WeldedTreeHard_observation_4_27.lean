-- Prove2me | Theorems.hex_a8.hex_8f.Thm_WeldedTreeHard_observation_4_27
-- name    : WeldedTreeHard.observation_4_27
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:40.016506+00:00
-- url     : https://prove2.me/theorems/a88f3338-3bd8-55ab-97b5-f7f4a4cb26fe
-- title:
--   Observation 4.27 — Π_ρζ_b = ζ_b, Π_ρVζ_b = Vζ_b and Π_ρζ′_b = ζ′_b
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   For every assignment group $b\in B_{V,a,j}$ ($j\in[0,T]$, any type) and all coefficients: $\Pi_\rho\zeta_b=\zeta_b$, $\Pi_\rho V\zeta_b=V\zeta_b$, $\Pi_\rho\zeta'_b=\zeta'_b$ (102).
--
--   Differences from the source:
--   - reading: C^out "forms a valid instance which can be created using c̃pWT" (p. 32) → the logical graph of C^out ∪ {ρ} is a forest (in ValidDesc); reason: the only property the proofs use (proof of Lemma 4.17, p. 33, via Lemma 4.7); "can be created" is not otherwise defined
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: color sequences τβ, maps ϕ : H → V_n ∪ {⊥}, locations of 𝒫 = (([0,M]∖{r})×{o}) ∪ (H×{i}) → lists with τβ = τ ++ [β]; ϕ as a map ↥H → Option (Fin |V_n|) used through a total function (⊥ off H); locations Sum.inl u / Sum.inr τ; P as its set of pairs; reason: a change of representation; same objects
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Observation 4.27, p. 42

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Observation 4.27** (Miloschewsky–Podder, arXiv:2609.20651v1, Observation 4.27, p. 42). Fix some type
{(i), (ii), (iii), (iv)} and a group `b`. Then `Π_ρ ζ_b = ζ_b`, `Π_ρ V ζ_b = V ζ_b`, `Π_ρ ζ'_b = ζ'_b` (102).

**Formalization Note.** For `b ∈ B_{V,a,j}`, `j ∈ [0, T]`, and any coefficients. Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem observation_4_27 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (a : QReg n × W) (V : Prim) (j : ℕ) (hj : j ≤ (numSteps q))
    (g : AGroup (n / 2) G) (hg : IsGroup (n / 2) G ρ σ (numSteps q) V a j g) (c₀ : ℂ) (c : AVal → ℂ) :
    projRho (n / 2) G W ρ (zeta (n / 2) G ρ σ a g c₀ c) = zeta (n / 2) G ρ σ a g c₀ c ∧
      projRho (n / 2) G W ρ (primOpA (n / 2) G W V (zeta (n / 2) G ρ σ a g c₀ c)) =
        primOpA (n / 2) G W V (zeta (n / 2) G ρ σ a g c₀ c) ∧
      projRho (n / 2) G W ρ (zetaP (n / 2) G ρ σ a g c₀ c) = zetaP (n / 2) G ρ σ a g c₀ c := by sorry

end WeldedTreeHard
