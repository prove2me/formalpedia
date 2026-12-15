-- Prove2me | Theorems.hex_54.hex_c5.Thm_KeylQIT_GraphCodes_theorem_4_4_1
-- name    : KeylQIT.GraphCodes.theorem_4_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:20:37.492711+00:00
-- url     : https://prove2.me/theorems/54c5d9c8-a5dc-563a-8748-513e3e970583
-- title:
--   Theorem 4.4.1 — the graph code V_Γ detects Z ⊂ Y if Σ_{l∈X∪Z} Γ_kl g_l = 0 (k ∈ Y∖Z) forces g_X = 0 and Σ_{l∈Z} Γ_kl g_l = 0 (k ∈ X) over Z_d (corrected: index set Y∖E read as Y∖Z; V_Γ normalized)
-- statement:
--   Let $d\ge1$ and let $\Gamma$ be an undirected graph with input vertices $X=\{1,\dots,N\}$ and output vertices $Y=\{N+1,\dots,N+M\}$, with adjacency matrix $\Gamma$. Let $V_\Gamma:\mathcal H_1^{\otimes N}\to\mathcal H_1^{\otimes M}$ ($\mathcal H_1=\mathbb C^d$) be the graph code of (4.29), $\langle j_{N+1}\dots j_{N+M}|V_\Gamma|j_1\dots j_N\rangle=d^{-M/2}\exp\big(\frac{i\pi}{d}\vec j\cdot\Gamma\vec j\big)$, and let $Z\subset Y$. Suppose that every $g\in\mathbb Z_d^{X\cup Z}$ satisfying
--   $$\sum_{l\in X\cup Z}\Gamma_{kl}g_l=0,\qquad k\in Y\setminus Z\qquad(4.31)$$
--   also satisfies
--   $$g_l=0,\ l\in X\qquad\text{and}\qquad\sum_{l\in Z}\Gamma_{kl}g_l=0,\ k\in X,\qquad(4.32)$$
--   where all sums are computed in $\mathbb Z_d$. Then $V_\Gamma$ detects the error configuration $Z$: for every $F\in\mathfrak E(Z)$ there is $\omega(F)$ with $\langle V_\Gamma\psi,FV_\Gamma\phi\rangle=\omega(F)\langle\psi,\phi\rangle$ for all $\psi,\phi$.
--
--   Differences from the source:
--   - correction: index set $k\in Y\setminus E$ in (4.31) → $k\in Y\setminus Z$; reason: $E$ is not defined at this point (the only $\mathfrak E$ is the error space, a set of operators), and the Schlingemann–Werner condition [137] that the theorem quotes ranges over the output vertices outside the error configuration. A brute-force check of this reading (300 random graphs, $d\in\{2,3\}$, $N\le2$, $M\le4$, $|Z|\le2$: in all 617 cases where the hypothesis holds, $V_\Gamma$ detects $Z$) is recorded in MODERATION_NOTES.md.
--   - correction: (4.29) printed without normalization although $V_\Gamma$ is called an isometry → factor $d^{-M/2}$ in `graphCode`; reason: every printed column has norm $d^{M/2}$. Detection (4.30) is invariant under rescaling $V$, since $\omega$ absorbs the constant, so the theorem's content is unchanged. With the factor, (4.30) for $F=\mathbb 1$ makes $V_\Gamma$ an isometry whenever the hypothesis holds.
--   - reading: "undirected Graph" with adjacency matrix $\Gamma_{jk}\in\{0,1\}$ → a `SimpleGraph` (symmetric, no self-loops) and `G.adjMatrix`; reason: the book's graphs (Figure 4.5) have no loops. Without loops $\vec j\cdot\Gamma\vec j=2\sum_{\text{edges}}j_kj_l$, so the phase in (4.29) is well defined on $\mathbb Z_d$ for every $d$. With a loop it changes sign under $j_k\mapsto j_k+d$ for odd $d$.
--   - encoding: $\vec j\in\mathbb Z_d^{N+M}$ in (4.29) → representatives $0,\dots,d-1$ (`Fin d`); reason: the phase does not depend on representatives (previous item); same instances.
--   - encoding: vertices $X=\{1,\dots,N\}$, $Y=\{N+1,\dots,N+M\}$, $Z\subset Y$ → `Fin N ⊕ Fin M`, `Z : Finset (Fin M)`; reason: relabeling; same instances.
--   - encoding: $g\in\mathbb Z_d^{X\cup Z}$ → `g : Fin N ⊕ Fin M → ZMod d` whose values off $X\cup Z$ do not occur in (4.31)–(4.32); $\Gamma_{kl}$ reduced into `ZMod d`; reason: same instances.
--   - encoding: "detects" defined for an error correcting code (an isometry) → `Detects`, i.e. (4.30) for the matrix $V_\Gamma$; reason: under the hypothesis, (4.30) with $F=\mathbb 1$ and unit columns gives $V_\Gamma^*V_\Gamma=\mathbb 1$, so the conclusion is the book's.
--   - encoding: $\mathcal H_1=\mathbb C^d$ a $d$-level system → `0 < d`; reason: a $d$-level system has $d\ge1$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 4.4.1, p. 53

import Mathlib
import Definitions.hex_14.hex_a6.Def_KeylQIT_GraphCodes_Detects
import Definitions.hex_68.hex_8c.Def_KeylQIT_GraphCodes_graphCode

namespace KeylQIT.GraphCodes

open Matrix

/-- **Theorem 4.4.1** (Keyl, arXiv:quant-ph/0202122v1, p. 53): "The quantum code `V_Γ` defined in
Equation (4.29) detects the error configuration `Z ⊂ Y` if the system of equations
`Σ_{l ∈ X ∪ Z} Γ_kl g_l = 0, k ∈ Y \ E, g_l ∈ ℤ_d` (4.31) implies that
`g_l = 0, l ∈ X` and `Σ_{l ∈ Z} Γ_kl g_l = 0, k ∈ X` (4.32) holds."

Vertices are `Fin N ⊕ Fin M` (`Sum.inl n` the input vertex `n + 1 ∈ X`, `Sum.inr m` the output vertex
`N + m + 1 ∈ Y`), `Γ` is the adjacency matrix of the simple graph `G`, reduced into `ℤ_d = ZMod d`,
and `Z ⊂ Y` is a `Finset (Fin M)`. A label vector `g ∈ ℤ_d^{X ∪ Z}` is a function
`g : Fin N ⊕ Fin M → ZMod d` whose values off `X ∪ Z` are ignored. The hypothesis says: every such `g`
with `Σ_{l ∈ X ∪ Z} Γ_kl g_l = 0` for all `k ∈ Y \ Z` has `g_l = 0` for `l ∈ X` and
`Σ_{l ∈ Z} Γ_kl g_l = 0` for `k ∈ X`. The conclusion: the (normalized) graph code `V_Γ` detects `Z`.

**Formalization Note.** The printed index set `k ∈ Y \ E` of (4.31) is read as `k ∈ Y \ Z` (`E` is
undefined there; the condition of Schlingemann–Werner [137] ranges over the output vertices outside
the error configuration). `V_Γ` carries the normalization `d^{−M/2}`; detection is invariant under
rescaling `V`. `d ≥ 1`. -/
theorem theorem_4_4_1 (d N M : ℕ) (hd : 0 < d) (G : SimpleGraph (Fin N ⊕ Fin M))
    [DecidableRel G.Adj] (Z : Finset (Fin M))
    (h : ∀ g : Fin N ⊕ Fin M → ZMod d,
      (∀ k : Fin M, k ∉ Z →
        ∑ n : Fin N, G.adjMatrix (ZMod d) (Sum.inr k) (Sum.inl n) * g (Sum.inl n) +
          ∑ m ∈ Z, G.adjMatrix (ZMod d) (Sum.inr k) (Sum.inr m) * g (Sum.inr m) = 0) →
      (∀ n : Fin N, g (Sum.inl n) = 0) ∧
        ∀ k : Fin N, ∑ m ∈ Z, G.adjMatrix (ZMod d) (Sum.inl k) (Sum.inr m) * g (Sum.inr m) = 0) :
    Detects (graphCode d N M G) Z := by sorry

end KeylQIT.GraphCodes
