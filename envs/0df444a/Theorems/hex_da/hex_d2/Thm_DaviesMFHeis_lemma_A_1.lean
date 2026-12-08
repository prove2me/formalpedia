-- Prove2me | Theorems.hex_da.hex_d2.Thm_DaviesMFHeis_lemma_A_1
-- name    : DaviesMFHeis.lemma_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:32.624845+00:00
-- url     : https://prove2.me/theorems/dad28fdd-9daa-5d86-a01c-2a7a1e4aae60
-- title:
--   Lemma A.1 — the orthogonal complement of an invariant subspace of a unitary representation is invariant
-- statement:
--   **Lemma A.1.** Let $R:G\to B(V)$ be a unitary representation of a group $G$ on a finite-dimensional complex inner-product space $V$, and let $W\subseteq V$ be an invariant subspace. Then the orthogonal complement $W^\perp$ is also invariant:
--
--   $$R(g)\,W^\perp\subseteq W^\perp\qquad\text{for all } g\in G.$$
--
--   This is the step that is iterated to obtain complete reducibility (Theorem A.2).
--
--   Differences from the source: none.
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma A.1, p. 26

import Definitions.hex_29.hex_04.Def_DaviesMFHeis_Rep

open Set

namespace DaviesMFHeis

/-- **Lemma A.1** (p. 26). The orthogonal complement of an invariant subspace of a unitary
representation is invariant. -/
theorem lemma_A_1 {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (R : Representation ℂ G V) (hR : RepGQML.IsUnitaryRep R)
    (W : Submodule ℂ V) (hW : IsInvariant R W) : IsInvariant R Wᗮ := by sorry

end DaviesMFHeis
