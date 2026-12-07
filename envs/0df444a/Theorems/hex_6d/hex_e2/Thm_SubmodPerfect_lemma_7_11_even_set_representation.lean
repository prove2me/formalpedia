-- Prove2me | Theorems.hex_6d.hex_e2.Thm_SubmodPerfect_lemma_7_11_even_set_representation
-- name    : SubmodPerfect.lemma_7_11_even_set_representation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-10-31T07:52:14.78046+00:00
-- url     : https://prove2.me/theorems/6de20abf-85dd-4099-9f96-66bcfb214979
-- title:
--   Lemma 7.11 — the even set representation of $R\setminus\beta$ is an iterated even set
-- statement:
--   Throughout, the common assumptions of Sections 6 and 7.1–7.2 hold: $c\in[\tfrac12,1)$, $\delta\ge1$ and $d\ge\delta+3$ are integers, $G$ is a connected paw-friendly graph in which every vertex has degree at most $\delta$, $w:V(G)\to[0,1]$ is a weight function with $w(G)=1$, and $G$ has no $d$-bounded $(w,c)$-balanced separator. $S_v=(A_v,C_v,B_v)$ is the canonical star separation of $v$, $O$ is an injective ordering of $V(G)$, $X$ is the $O$-star covering, and $\beta$ is the star-free bag. Let $(X_1,X_2)$ be a bipartition of $\beta$ into independent sets, $R$ the core bag, $\ell$ a linear extension of $\le_A$, and $(L_1,\dots,L_{\delta^2})$ the even set representation of $R\setminus\beta$ with prefixes $\mathrm{Pre}(L_i)$. Let $1\le i\le\delta^2$, $x,y\in L_i$, and let $P$ be an induced path of $G$ from $x$ to $y$ with interior
--
--   $$P^*\subseteq V(G)\setminus\bigl(\beta\cup\mathrm{Pre}(L_i)\bigr).$$
--
--   Then $P$ has even length.
--
--   Equivalently, $(L_1,\dots,L_{\delta^2})$ is a $\delta^2$-iterated even set of $G\setminus\beta$; with Lemma 7.5 this makes $(X_1,X_2,L_1,\dots,L_{\delta^2})$ a $(\delta^2+2)$-iterated even set of $G$.
--
--   **Formalization Note** $\ell$ is any injective map into $\mathbb N$ with $u\le_Av$, $u\ne v$ implying $\ell(u)<\ell(v)$; $\ell_x$ is the rank of a vertex of $D_x=A_x\cap R$ in the $\ell$-order.
--
--   Differences from the source:
--   - generalization: G has maximum degree δ → every vertex of G has degree at most δ (δ ≥ 1); reason: the source's statement is the case where δ is the maximum degree; for a graph of maximum degree δ′ ≤ δ the hypotheses on d and the conclusion only weaken with δ, so the source's statement at δ′ implies the Lean one
--   - encoding: the canonical star separations S_v and a fixed ordering O of V(G) → a family S with S v a canonical star separation for v for every v, and an injective O : V → ℕ; reason: under the hypotheses the canonical star separation of every vertex exists and is unique (Lemma 4.1), so quantifying over all choices changes no instance; only the order induced by O is used
--   - encoding: ℓ : V(G) → {1, …, |V(G)|} a linear extension and ℓ_x : D_x → {1, …, |D_x|} order-isomorphic → ℓ injective into ℕ extending ≤A, and ℓ_x the rank in D_x; reason: only the induced orders are used; same L_i
--   - encoding: induced subgraphs, paths and weight functions w : V(G) → [0, 1] → vertex sets (Finset), induced paths as lists, and w : V → ℝ with values in [0, 1] on the vertex set; reason: Lean convention; same instances
-- source:
--   Abrishami, Chudnovsky, Dibek, Vušković, Submodular functions and perfect graphs, arXiv:2110.00108v2 [math.CO] (preprint, 7 Jan 2024), https://arxiv.org/abs/2110.00108v2, Lemma 7.11, p.25 (even set representation p.24; common assumptions for Sections 7.1 and 7.2, p.22)

import Mathlib
import Definitions.hex_04.hex_11.Def_SubmodPerfect_Graphs
import Definitions.hex_6d.hex_9b.Def_SubmodPerfect_Wheels
import Definitions.hex_49.hex_58.Def_SubmodPerfect_StarSeparations

set_option autoImplicit false
open Classical

namespace SubmodPerfect

/-- Abrishami, Chudnovsky, Dibek, Vušković, *Submodular functions and perfect graphs*, arXiv:2110.00108v2, Lemma 7.11, p.25.

Let `(L₁, …, L_{δ²})` be the even set representation of `R \ β`. Let `1 ≤ i ≤ δ²`, `x, y ∈ Lᵢ`,
and let `P` be a path from `x` to `y` with `P* ⊆ G \ (β ∪ Pre(Lᵢ))`. Then `P` is even.

**Formalization Note.** The common assumptions of Sections 6 and 7.1–7.2 (pp.19–20, p.22) are explicit hypotheses:
`c ∈ [1/2, 1)`, positive integers `d ≥ δ + 3`, `G` connected and paw-friendly with maximum degree
(at most) `δ`, a weight function `w : V → [0, 1]` with `w(G) = 1`, no `d`-bounded
`(w, c)`-balanced separator, a family `S` of canonical star separations (`S v` is a canonical
star separation for `v`), and an ordering `O`. The `O`-star covering is `starCovering S O` and the
star-free bag is `starFreeBag S O`. `(X₁, X₂)` is any bipartition of `β`, `R` the core bag, `ℓ` any
linear extension of `≤A`, and `Lᵢ = evenSetRep S X₁ R ℓ δ i`, `Pre(Lᵢ) = evenSetRepPrefix …`.
`P` is an induced path of `G`; `P* = V(P) \ {x, y}`. -/
theorem lemma_7_11_even_set_representation {V : Type*} [Fintype V]
    (c : ℝ) (hc : 1 / 2 ≤ c ∧ c < 1) (d δ : ℕ) (hδ : 1 ≤ δ) (hdδ : δ + 3 ≤ d)
    (G : SimpleGraph V) (hconn : G.Connected) (hpf : IsPawFriendly G) (hdeg : MaxDegreeLe G δ)
    (w : V → ℝ) (hw : IsWeightFunctionOn w Finset.univ) (hw1 : wsum w Finset.univ = 1)
    (hnosep : ¬ HasBoundedBalancedSepIn G Finset.univ w c d)
    (S : V → Sep V) (hS : ∀ v, IsCanonicalStarSep G w v (S v)) (O : V → ℕ)
    (hO : Function.Injective O)
    (X₁ X₂ : Finset V) (hbip : IsBipartition G (starFreeBag S O) X₁ X₂)
    (ℓ : V → ℕ) (hℓ : IsLinearExtension S O ℓ) :
    ∀ i, 1 ≤ i → i ≤ δ ^ 2 →
      ∀ x ∈ evenSetRep S X₁ (coreBag S (starFreeBag S O) X₂) ℓ δ i,
      ∀ y ∈ evenSetRep S X₁ (coreBag S (starFreeBag S O) X₂) ℓ δ i,
      ∀ P : List V, IsPathFrom G P x y →
        (∀ z ∈ P, z ≠ x → z ≠ y →
          z ∉ starFreeBag S O ∧
            z ∉ evenSetRepPrefix S X₁ (coreBag S (starFreeBag S O) X₂) ℓ δ i) →
        Even (P.length - 1) := by sorry

end SubmodPerfect
