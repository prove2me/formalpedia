-- Prove2me | Theorems.hex_5f.hex_6f.Thm_WeldedTreeHard_proposition_4_20
-- name    : WeldedTreeHard.proposition_4_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:01.220116+00:00
-- url     : https://prove2.me/theorems/5f6f5901-39a4-55a6-8d8b-53228b619e3d
-- title:
--   Proposition 4.20 — base databases: I_⊥(V,a,J) = I on the |+⟩ state, the actions (85)-(86) of V on ξ, and the orthonormality (87)
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   (84) For every compression primitive $V$ and database $I$ with $I=I_\perp(V,a,I)$, every database $J$ with $\langle a,J|V|a,I\rangle\ne0$ has $I_\perp(V,a,J)=I$. For every assignment group $b\in B_{V,a,j}$ ($j\in[0,T]$) and good maps $\phi,\phi'$ of its base: (85) $V|\xi_\perp(\phi)\rangle=m_\phi^{-1/2}\sum_{y\in\mathcal Z_\phi}|\xi_y(\phi)\rangle$; (86) $V|\xi_z(\phi)\rangle=|\xi_z(\phi)\rangle+(|\xi_\perp(\phi)\rangle-V|\xi_\perp(\phi)\rangle)/\sqrt{m_\phi}$ for $z\in\mathcal Z_\phi$; (87) $\langle\xi_y(\phi)|\xi_z(\phi')\rangle=1[\phi=\phi']1[y=z]$ for $y\in\{\perp\}\cup\mathcal Z_\phi$, $z\in\{\perp\}\cup\mathcal Z_{\phi'}$.
--
--   Differences from the source:
--   - reading: "every database J in the associated |+⟩ state" → every J with ⟨a, J|V|a, I⟩ ≠ 0; reason: V maps |a, I⟩ to the |+⟩ state of its block
--   - reading: (85)-(87) stated for "ϕ" and the states ξ without naming the group → for the states ξ of any assignment group b ∈ B_{V,a,j} and good maps of its base; ϕ = ϕ′ meaning equality on H; reason: the setting of p. 36 in which ξ, 𝒵_ϕ and m_ϕ are defined
--   - reading: C^out "forms a valid instance which can be created using c̃pWT" (p. 32) → the logical graph of C^out ∪ {ρ} is a forest (in ValidDesc); reason: the only property the proofs use (proof of Lemma 4.17, p. 33, via Lemma 4.7); "can be created" is not otherwise defined
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: color sequences τβ, maps ϕ : H → V_n ∪ {⊥}, locations of 𝒫 = (([0,M]∖{r})×{o}) ∪ (H×{i}) → lists with τβ = τ ++ [β]; ϕ as a map ↥H → Option (Fin |V_n|) used through a total function (⊥ off H); locations Sum.inl u / Sum.inr τ; P as its set of pairs; reason: a change of representation; same objects
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Proposition 4.20 (Base databases), p. 37

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Proposition 4.20** (Base databases; Miloschewsky–Podder, arXiv:2609.20651v1, Proposition 4.20, p. 37). Fix
some compression operator `V` and a database `I` such that `I = I_⊥(V, a, I)`. For every database `J` in the
associated `|+⟩` state, `I_⊥(V, a, J) = I` (84). Additionally,
`V |ξ_⊥(ϕ)⟩ = (1/√m_ϕ) Σ_{y ∈ 𝒵_ϕ} |ξ_y(ϕ)⟩` (85), `V |ξ_z(ϕ)⟩ = |ξ_z(ϕ)⟩ + (|ξ_⊥(ϕ)⟩ − V |ξ_⊥(ϕ)⟩)/√m_ϕ` (86).
Furthermore, for every `ϕ, ϕ'` such that `G_{D_⊥}(ϕ) = G_{D_⊥}(ϕ') = 1`,
`⟨ξ_y(ϕ)|ξ_z(ϕ')⟩ = 1[ϕ = ϕ'] 1[y = z]` (87), where `y ∈ {⊥} ∪ 𝒵_ϕ` and `z ∈ {⊥} ∪ 𝒵_{ϕ'}`.

**Formalization Note.** The databases `J` of the associated `|+⟩` state are those with
`⟨a, J| V |a, I⟩ ≠ 0`. (85)–(87) are for the vectors `ξ` of an assignment group `b ∈ B_{V,a,j}` (any type,
`j ∈ [0, T]`) and good maps of its base, `z ∈ 𝒵_ϕ` in (86); `ϕ = ϕ'` means equality on `H`. `V` acts with the
identity on the workspace. Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem proposition_4_20 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (a : QReg n × W) :
    (∀ (V : Prim) (I : Db (n / 2) G), botDb (n / 2) G V a I = I →
      ∀ J : Db (n / 2) G,
        inner ℂ (WeldedPath.ket (a, J)) (primOpA (n / 2) G W V (WeldedPath.ket (a, I))) ≠ 0 →
        botDb (n / 2) G V a J = I) ∧
    ∀ (V : Prim) (j : ℕ), j ≤ (numSteps q) → ∀ g : AGroup (n / 2) G, IsGroup (n / 2) G ρ σ (numSteps q) V a j g →
      (∀ ϕ, Good (n / 2) G ρ σ g.base ϕ →
        primOpA (n / 2) G W V (g.xi (n / 2) G ρ a ϕ none) =
            ((Real.sqrt (g.mphi (n / 2) G ρ σ a ϕ : ℝ))⁻¹ : ℂ) •
              ∑ y ∈ g.Zphi (n / 2) G ρ σ a ϕ, g.xi (n / 2) G ρ a ϕ (some y) ∧
        ∀ z ∈ g.Zphi (n / 2) G ρ σ a ϕ,
          primOpA (n / 2) G W V (g.xi (n / 2) G ρ a ϕ (some z)) =
            g.xi (n / 2) G ρ a ϕ (some z) +
              ((Real.sqrt (g.mphi (n / 2) G ρ σ a ϕ : ℝ))⁻¹ : ℂ) •
                (g.xi (n / 2) G ρ a ϕ none - primOpA (n / 2) G W V (g.xi (n / 2) G ρ a ϕ none))) ∧
      ∀ ϕ ϕ', Good (n / 2) G ρ σ g.base ϕ → Good (n / 2) G ρ σ g.base ϕ' →
      ∀ y z : Option AVal,
        (y = none ∨ ∃ y' ∈ g.Zphi (n / 2) G ρ σ a ϕ, y = some y') →
        (z = none ∨ ∃ z' ∈ g.Zphi (n / 2) G ρ σ a ϕ', z = some z') →
        inner ℂ (g.xi (n / 2) G ρ a ϕ y) (g.xi (n / 2) G ρ a ϕ' z) =
          if (∀ τ ∈ g.base.H, ϕ τ = ϕ' τ) ∧ y = z then 1 else 0 := by sorry

end WeldedTreeHard
