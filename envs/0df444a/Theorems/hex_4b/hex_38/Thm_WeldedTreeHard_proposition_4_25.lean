-- Prove2me | Theorems.hex_4b.hex_38.Thm_WeldedTreeHard_proposition_4_25
-- name    : WeldedTreeHard.proposition_4_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:54.43387+00:00
-- url     : https://prove2.me/theorems/4b384988-0221-5171-84eb-594d764caf28
-- title:
--   Proposition 4.25 — a nonzero error coefficient ⟨a, J|Vζ_b − ζ′_b⟩ determines a good ϕ with I_⊥(V, a, J) = I_ϕ
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   For every assignment group $b\in B_{V,a,j}$ ($j\in[0,T]$, any type), all coefficients and every database $J$: if $\langle a,J|V\zeta_b-\zeta'_b\rangle\ne0$ then there is $\phi$ with $G_{D_\perp}(\phi)=1$ and $I_\perp(V,a,J)=I_\phi$.
--
--   Differences from the source:
--   - reading: C^out "forms a valid instance which can be created using c̃pWT" (p. 32) → the logical graph of C^out ∪ {ρ} is a forest (in ValidDesc); reason: the only property the proofs use (proof of Lemma 4.17, p. 33, via Lemma 4.7); "can be created" is not otherwise defined
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: color sequences τβ, maps ϕ : H → V_n ∪ {⊥}, locations of 𝒫 = (([0,M]∖{r})×{o}) ∪ (H×{i}) → lists with τβ = τ ++ [β]; ϕ as a map ↥H → Option (Fin |V_n|) used through a total function (⊥ off H); locations Sum.inl u / Sum.inr τ; P as its set of pairs; reason: a change of representation; same objects
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Proposition 4.25, p. 41

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Proposition 4.25** (Miloschewsky–Podder, arXiv:2609.20651v1, Proposition 4.25, p. 41). Fix a group
`b ∈ B_{V,a,j}`, an algorithm basis `a` and a database `J`. If `⟨a, J|V ζ_b − ζ'_b⟩ ≠ 0`, then there exists some
`ϕ` such that `G_{D_⊥}(ϕ) = 1` and `I_⊥(V, a, J) = I_ϕ`.

**Formalization Note.** For groups of any type, `j ∈ [0, T]`, and any coefficients in (89) (for type (iv),
`ζ'_b` has `c'_⊥ = c_1`, `c'_1 = c_⊥`). Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem proposition_4_25 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (a : QReg n × W) (V : Prim) (j : ℕ) (hj : j ≤ (numSteps q))
    (g : AGroup (n / 2) G) (hg : IsGroup (n / 2) G ρ σ (numSteps q) V a j g) (c₀ : ℂ) (c : AVal → ℂ)
    (J : Db (n / 2) G)
    (hJ : inner ℂ (WeldedPath.ket (a, J))
      (primOpA (n / 2) G W V (zeta (n / 2) G ρ σ a g c₀ c) - zetaP (n / 2) G ρ σ a g c₀ c) ≠ 0) :
    ∃ ϕ, Good (n / 2) G ρ σ g.base ϕ ∧ botDb (n / 2) G V a J = Iphi g.base ρ ϕ := by sorry

end WeldedTreeHard
