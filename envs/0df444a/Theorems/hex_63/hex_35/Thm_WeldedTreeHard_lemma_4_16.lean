-- Prove2me | Theorems.hex_63.hex_35.Thm_WeldedTreeHard_lemma_4_16
-- name    : WeldedTreeHard.lemma_4_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:32.884546+00:00
-- url     : https://prove2.me/theorems/6335e177-3c50-5e46-97b6-8c76dd9655e2
-- title:
--   Lemma 4.16 — goodness probability: Pr_{µ_H}[G_D = 0] ≤ δ = 256(T+1)²/√N for every D ∈ 𝒟
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   For every description $D\in\mathcal D$: $\Pr_{\phi\sim\mu_H}[G_D(\phi)=0]\le\delta:=256(T+1)^2/\sqrt N$.
--
--   Differences from the source:
--   - reading: C^out "forms a valid instance which can be created using c̃pWT" (p. 32) → the logical graph of C^out ∪ {ρ} is a forest (in ValidDesc); reason: the only property the proofs use (proof of Lemma 4.17, p. 33, via Lemma 4.7); "can be created" is not otherwise defined
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: color sequences τβ, maps ϕ : H → V_n ∪ {⊥}, locations of 𝒫 = (([0,M]∖{r})×{o}) ∪ (H×{i}) → lists with τβ = τ ++ [β]; ϕ as a map ↥H → Option (Fin |V_n|) used through a total function (⊥ off H); locations Sum.inl u / Sum.inr τ; P as its set of pairs; reason: a change of representation; same objects
--   - encoding: σ ∈ {→, ←} → σ : Bool (true = →); reason: a relabeling
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 4.16 (Goodness probability), p. 32

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 4.16** (Goodness probability; Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.16, p. 32). For every
`D ∈ 𝒟`, `Pr_{µ_H}[G_D = 0] ≤ δ := 256(T + 1)²/√N`.

**Formalization Note.** Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem lemma_4_16 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (D : Desc (n / 2) G) (hD : ValidDesc (n / 2) G ρ σ (numSteps q) D) :
    probMu (n / 2) G ρ σ D.H (fun ϕ => ¬ Good (n / 2) G ρ σ D ϕ) ≤ deltaT n (numSteps q) := by sorry

end WeldedTreeHard
