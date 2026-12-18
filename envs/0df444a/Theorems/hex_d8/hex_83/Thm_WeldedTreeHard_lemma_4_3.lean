-- Prove2me | Theorems.hex_d8.hex_83.Thm_WeldedTreeHard_lemma_4_3
-- name    : WeldedTreeHard.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:17.264564+00:00
-- url     : https://prove2.me/theorems/d883601d-7e9d-5e6d-84a8-750276abfcab
-- title:
--   Lemma 4.3 — a fresh edge insertion adds one logical edge g with |g ∩ Supp(I)| = 1 and |g ∩ V̂(I)| ≤ 1
-- statement:
--   Let $n\ge16$ be even. Fix a query $|l,\alpha\rangle_X$ and a database $I=(L,C)$ on which $\widetilde{pC}_{edg}$ does not act as the identity ($l\ne0$, $v=L^{-1}(l)$, $e=e_\alpha(v)$ with $b=b_{edg}(e)\in B_{edg}$, nonempty available set $\mathcal A^{\varsigma}_{e,b,I}$, $\varsigma=\to$ iff $v=tail(e)$) and whose queried assignment is absent ($e\notin\mathrm{Dom}(C_b)$ for $\to$, $e\notin\mathrm{Im}(C_b)$ for $\leftarrow$). For every child $J=(L,C[e\to f])$ (resp. $(L,C[f\to e])$), $f\in\mathcal A^{\varsigma}_{e,b,I}$, there is a logical edge $g=\{u,w\}$ with $\hat E(J)=\hat E(I)\sqcup\{g\}$, $|g\cap Supp(I)|=1$ and $|g\cap\hat V(I)|\le1$.
--
--   Differences from the source:
--   - reading: "some database I which is not acted as identity by p̃C_edg" → l ≠ 0, v = L^{-1}(l), e = e_α(v) ≠ ⊥ with b_edg(e) ∈ B_edg, and a nonempty available set; reason: the cases in which (25) with (43)/(45) is not the identity on |I⟩
--   - encoding: a logical edge g and ⊔ → g = {u, w} with u ≠ w, s(u, w) ∉ Ê(I) and Ê(J) = insert g Ê(I); reason: a disjoint union with one new element
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 4.3, p. 24

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 4.3** (Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.3, p. 24). Fix some query basis `|l, α⟩_X`
and some database `I` which is not acted as identity by `p̃C_edg`, and assume that the queried edge
assignment is absent. For any database `J` which appears as a child in the plus state in (43) and (45),
there exists some logical edge `g` such that `Ê(J) = Ê(I) ⊔ {g}` (47), `|g ∩ Supp(I)| = 1` (48),
`|g ∩ V̂(I)| ≤ 1` (49).

**Formalization Note.** "Not acted as identity by `p̃C_edg`": `l ≠ 0`, `l ∈ Im(L)` with `v = L^{-1}(l)`,
`e = e_α(v) ≠ ⊥` with `b = b_edg(e) ∈ B_edg` (`permData`; direction `→` if `v = tail(e)`), and the available
set `A^ς_{e,b,I}` is nonempty. "The queried edge assignment is absent": `e ∉ Dom(C_b)` (`→`) or
`e ∉ Im(C_b)` (`←`). The children are `J = (L, C[e → f])` (`→`) or `(L, C[f → e])` (`←`), `f ∈ A^ς_{e,b,I}`.
The logical edge is `g = {u, w}` with `u ≠ w`; `⊔` is a union with `g ∉ Ê(I)`. `n ≥ 16` even, `l = n/2`. -/
theorem lemma_4_3 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (x : ℕ) (α : Fin 3) (I : Db (n / 2) G) (v : ℕ) (b : PClass n (n / 2))
    (e : ↥(G.classEdges (n / 2) b.1)) (dir : Bool) (hx : x ≠ 0) (hv : invL I.1 x = some v)
    (he : permData (n / 2) G v α = some ⟨b, e, dir⟩)
    (habs : if dir then I.2 b (edgeIdx (n / 2) G b e) = none
      else (I.2 b).symm (edgeIdx (n / 2) G b e) = none)
    (hne : (avail I b dir).Nonempty) (f : ↥(G.classEdges (n / 2) b.1)) (hf : f ∈ avail I b dir) :
    let J : Db (n / 2) G := (I.1, if dir then addRec I.2 b e f else addRec I.2 b f e)
    ∃ u w : ℕ, u ≠ w ∧ s(u, w) ∉ logEdges I ∧ logEdges J = insert s(u, w) (logEdges I) ∧
      (({u, w} : Finset ℕ) ∩ supp I).card = 1 ∧ (({u, w} : Finset ℕ) ∩ logVerts I).card ≤ 1 := by sorry

end WeldedTreeHard
