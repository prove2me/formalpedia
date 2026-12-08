-- Prove2me | Theorems.hex_6a.hex_ad.Thm_WeldedTreeHard_lemma_4_15
-- name    : WeldedTreeHard.lemma_4_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:51.120466+00:00
-- url     : https://prove2.me/theorems/6aadf027-7613-51c4-92a5-05cf95472f7a
-- title:
--   Lemma 4.15 — a fixed valid color sequence leaves V_mid with probability at most 8h/√N under µ_H
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   For every set $H$ of valid color sequences containing $\epsilon$ and all prefixes, and every $\tau=(\tau_1,\dots,\tau_h)\in H$: $\Pr_{\phi\sim\mu_H}[\exists i\in[h]:\phi(\tau_{\le i})\notin V_{mid}]\le8h/\sqrt N$ ($\phi(\tau_{\le i})=\perp$ counts as $\notin V_{mid}$).
--
--   Differences from the source:
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: color sequences τβ, maps ϕ : H → V_n ∪ {⊥}, locations of 𝒫 = (([0,M]∖{r})×{o}) ∪ (H×{i}) → lists with τβ = τ ++ [β]; ϕ as a map ↥H → Option (Fin |V_n|) used through a total function (⊥ off H); locations Sum.inl u / Sum.inr τ; P as its set of pairs; reason: a change of representation; same objects
--   - encoding: σ ∈ {→, ←} → σ : Bool (true = →); reason: a relabeling
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 4.15 (Fixed color sequences do not escape), p. 31

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 4.15** (Fixed color sequences do not escape; Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.15,
p. 31). Fix some valid color sequence `τ = (τ_1, …, τ_h) ∈ H`. Then
`Pr_{ϕ ∼ µ_H(ϕ)}[∃ i ∈ [h] s.t. ϕ(τ_{≤i}) ∉ V_mid] ≤ 8h/√N`.

**Formalization Note.** `H` is any set of valid color sequences containing `ϵ` and all prefixes;
`ϕ(τ_{≤i}) ∉ V_mid` includes `ϕ(τ_{≤i}) = ⊥`. Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem lemma_4_15 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (H : Finset (List (Fin 3))) (hH : IsColorTree ρ.1 H)
    (τ : List (Fin 3)) (hτ : τ ∈ H) :
    probMu (n / 2) G ρ σ H
        (fun ϕ => ∃ i, 1 ≤ i ∧ i ≤ τ.length ∧ ∀ u, ϕ (τ.take i) = some u → u ∉ Vmid n (n / 2)) ≤
      8 * (τ.length : ℝ) / Real.sqrt (2 ^ n) := by sorry

end WeldedTreeHard
