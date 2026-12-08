-- Prove2me | Theorems.hex_84.hex_1e.Thm_WeldedTreeHard_observation_4_21
-- name    : WeldedTreeHard.observation_4_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:52.304621+00:00
-- url     : https://prove2.me/theorems/841ed8bf-6a47-5a3e-8bd8-067b9c5bef21
-- title:
--   Observation 4.21 — good weight: Σ_ϕ µ_H(ϕ)‖(1 − Π_ϕ)|d⟩‖² = Σ_z |d_z|²(p_{D⊥} − p_{D_z}) ≤ δ‖|d⟩‖²
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   For every assignment group $b\in B_{V,a,j}$ of type (i), (ii) or (iii) ($j\in[0,T]$) and every vector $|d\rangle=d_\perp|\perp\rangle+\sum_{z\in\mathcal Z}d_z|z\rangle$ with coefficients independent of $\phi$: $\sum_{\phi:G_{D_\perp}(\phi)=1}\mu_H(\phi)\|(1-\Pi_\phi)|d\rangle\|^2=\sum_{z\in\mathcal Z}|d_z|^2(p_{D_\perp}-p_{D_z})\le\delta\||d\rangle\|^2$ (91).
--
--   Differences from the source:
--   - encoding: |d⟩ = d⊥|⊥⟩ + Σ_z d_z|z⟩ and Π_ϕ (88) → coefficients d⊥ ∈ ℂ, d : 𝒵 → ℂ with ‖(1 − Π_ϕ)|d⟩‖² = Σ_{z ∈ 𝒵, G_{D_z}(ϕ) = 0} |d_z|² and ‖|d⟩‖² = |d⊥|² + Σ_z |d_z|²; reason: the norms in the orthonormal basis {|⊥⟩, |z⟩}
--   - reading: C^out "forms a valid instance which can be created using c̃pWT" (p. 32) → the logical graph of C^out ∪ {ρ} is a forest (in ValidDesc); reason: the only property the proofs use (proof of Lemma 4.17, p. 33, via Lemma 4.7); "can be created" is not otherwise defined
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: color sequences τβ, maps ϕ : H → V_n ∪ {⊥}, locations of 𝒫 = (([0,M]∖{r})×{o}) ∪ (H×{i}) → lists with τβ = τ ++ [β]; ϕ as a map ↥H → Option (Fin |V_n|) used through a total function (⊥ off H); locations Sum.inl u / Sum.inr τ; P as its set of pairs; reason: a change of representation; same objects
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Observation 4.21 (Good weight), p. 38

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance
open Classical

namespace WeldedTreeHard

/-- **Observation 4.21** (Good weight; Miloschewsky–Podder, arXiv:2609.20651v1, Observation 4.21, p. 38). Fix some
vector `|d⟩ = d_⊥|⊥⟩ + Σ_{z ∈ 𝒵} d_z |z⟩` whose coefficients are independent of `ϕ`. Then
`Σ_{ϕ : G_{D_⊥}(ϕ) = 1} µ_H(ϕ) ‖(1 − Π_ϕ)|d⟩‖² = Σ_{z ∈ 𝒵} |d_z|² (p_{D_⊥} − p_{D_z}) ≤ δ ‖|d⟩‖²` (91).

**Formalization Note.** For an assignment group `b ∈ B_{V,a,j}` of type (i), (ii) or (iii) (`j ∈ [0, T]`), in
the orthonormal basis `{|⊥⟩, |z⟩ : z ∈ 𝒵}`; by (88), `‖(1 − Π_ϕ)|d⟩‖² = Σ_{z ∈ 𝒵 : G_{D_z}(ϕ) = 0} |d_z|²` and
`‖|d⟩‖² = |d_⊥|² + Σ_{z ∈ 𝒵} |d_z|²`. Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem observation_4_21 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (a : QReg n × W) (V : Prim) (j : ℕ) (hj : j ≤ (numSteps q))
    (g : AGroup (n / 2) G) (hg : IsGroup (n / 2) G ρ σ (numSteps q) V a j g) (hI : g.IsTypeI_III)
    (d₀ : ℂ) (d : AVal → ℂ) :
    (∑ ϕ : PhiH n g.base.H, if Good (n / 2) G ρ σ g.base (toTotal ϕ) then
        muH (n / 2) G ρ σ g.base.H (toTotal ϕ) *
          ∑ z ∈ (g.Zset (n / 2) G ρ σ a).filter
              (fun z => ¬ Good (n / 2) G ρ σ (g.ext (n / 2) G a z) (toTotal ϕ)), ‖d z‖ ^ 2
      else 0) =
      ∑ z ∈ g.Zset (n / 2) G ρ σ a,
        ‖d z‖ ^ 2 * (pDesc (n / 2) G ρ σ g.base - pDesc (n / 2) G ρ σ (g.ext (n / 2) G a z)) ∧
    ∑ z ∈ g.Zset (n / 2) G ρ σ a,
        ‖d z‖ ^ 2 * (pDesc (n / 2) G ρ σ g.base - pDesc (n / 2) G ρ σ (g.ext (n / 2) G a z)) ≤
      deltaT n (numSteps q) * (‖d₀‖ ^ 2 + ∑ z ∈ g.Zset (n / 2) G ρ σ a, ‖d z‖ ^ 2) := by sorry

end WeldedTreeHard
