-- Prove2me | Theorems.hex_bb.hex_7e.Thm_WeldedTreeHard_theorem_4_29
-- name    : WeldedTreeHard.theorem_4_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:57:17.146028+00:00
-- url     : https://prove2.me/theorems/bb7e4d71-86cc-5312-a9d8-3e68b194d2b7
-- title:
--   Theorem 4.29 — fixed-weld escape: ‖Π^bdry W_{ρ,t} A^σ_{ρ,t}|ψ_{t−1}⟩‖² ≤ (2¹⁴(T+1)⁴/√N)‖A^σ_{ρ,t}|ψ_{t−1}⟩‖²
-- statement:
--   Let $n\ge16$ be even and $\mathcal A$ a $q$-query algorithm ($q\ge1$) run with the fresh oracle $\widetilde{cpWT}$, decomposed into $T=8q+1$ steps $V_1,\dots,V_T$, $|\psi_t\rangle=V_t\cdots V_1|0\rangle_A|\perp\rangle_I$. For every weld record $\rho=(\alpha,e,f)$, direction $\sigma\in\{\to,\leftarrow\}$ and step $t\in[T]$,
--   $$\big\|\Pi^{bdry}_{\rho,\sigma}W_{\rho,t}A^\sigma_{\rho,t}|\psi_{t-1}\rangle\big\|^2\le\frac{2^{14}(T+1)^4}{\sqrt N}\,\big\|A^\sigma_{\rho,t}|\psi_{t-1}\rangle\big\|^2 .$$
--
--   Differences from the source:
--   - generalization: Eq. (61) 2^{14}(T+1)^4/√N < 1, a standing assumption of Section 4.3 (p. 30) → no assumption (61); reason: when (61) fails the factor is ≥ 1 and the bound holds because Π^bdry and W_{ρ,t} are contractions (p. 30: "the desired escape bound is trivial unless" (61)); specializes to the paper's statement
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: σ ∈ {→, ←} → σ : Bool (true = →); reason: a relabeling
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Theorem 4.29, p. 43

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Theorem 4.29** (Miloschewsky–Podder, arXiv:2609.20651v1, Theorem 4.29, p. 43). For every weld record
`ρ = (α, e, f)`, direction `σ ∈ {→, ←}` and step `t ∈ [T]`,
`‖Π^{bdry}_{ρ,σ} W_{ρ,t} A^σ_{ρ,t} |ψ_{t−1}⟩‖² ≤ (2^{14} (T + 1)^4/√N) ‖A^σ_{ρ,t} |ψ_{t−1}⟩‖²`.

**Formalization Note.** For every `q`-query algorithm (`q ≥ 1`) with the fresh oracle `c̃pWT` and its step
decomposition `V_1, …, V_T`, `T = 8q + 1` (p. 25); `|ψ_t⟩ = V_t ⋯ V_1 |0⟩_A |⊥⟩_I`; `n ≥ 16` even, any valid
welded tree, `l = n/2`. Eq. (61) (`2^{14}(T + 1)^4/√N < 1`), a standing assumption of Section 4.3, is not
assumed (when it fails the factor is at least `1`). -/
theorem theorem_4_29 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (t : ℕ) (ht1 : 1 ≤ t)
    (htT : t ≤ numSteps q) :
    ‖projBdry (n / 2) G W ρ σ (Wret (n / 2) G A ρ t (Adir (n / 2) G A ρ σ t (psiStep (n / 2) G A (t - 1))))‖ ^ 2
      ≤ (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) *
        ‖Adir (n / 2) G A ρ σ t (psiStep (n / 2) G A (t - 1))‖ ^ 2 := by sorry

end WeldedTreeHard
