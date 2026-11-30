-- Prove2me | Theorems.hex_76.hex_de.Thm_GeneralizedComplex_genType_le
-- name    : GeneralizedComplex.genType_le
-- status  : Proved
-- author  : @LG
-- created : 2026-10-12T23:52:34.416659+00:00
-- url     : https://prove2.me/theorems/76de4f8b-7e15-4828-8f46-e71a0404d65f
-- title:
--   A generalized almost complex structure has type at most $N$
-- statement:
--   Let $\mathcal J$ be a generalized almost complex structure on $T\oplus T^*$, $T=\mathbb R^N$, with $\sqrt{-1}$-eigenbundle $L$. Then
--   $$\operatorname{type}(L)=2N-\dim_{\mathbb R}\pi_T(L)\le N,$$
--   where $\pi_T(L)\subseteq T\otimes\mathbb C$ is the projection of $L$ to the tangent part.
--
--   While the type of a subspace can a priori be anything between $0$ and $2N$, generalized almost complex structures cannot exceed $N$.
--
--   Throughout, $T=\mathbb R^N$ models a tangent space of an $N$-manifold, $T^*$ its dual (identified with $\mathbb R^N$ via the standard dual basis), and $T\oplus T^*$ the generalized tangent space with the natural inner product $\langle X+\xi,Y+\eta\rangle=\tfrac12(\xi(Y)+\eta(X))$. A **generalized almost complex structure** is a real linear map $\mathcal J$ of $T\oplus T^*$ with $\mathcal J^2=-\mathrm{Id}$ and $\langle\mathcal J u,\mathcal J v\rangle=\langle u,v\rangle$; its $\sqrt{-1}$-eigenbundle is $L=\{v\in(T\oplus T^*)\otimes\mathbb C:\mathcal Jv=\sqrt{-1}\,v\}$.
--
--   **Formalization Note** The statement is fiberwise: $T\oplus T^*$ is the coordinate space `GIdx N → ℝ` (vector part on `Sum.inl`, one-form part on `Sum.inr`), endomorphisms are matrices indexed by `GIdx N`, and the complexification is `GIdx N → ℂ` with the real matrix acting through the coercion $\mathbb R\to\mathbb C$. All notions are those of the shared definition file `Definitions.Def_GeneralizedComplex_Basic`.
-- source:
--   Wikipedia, "Generalized complex structure", revision oldid=1288019306, https://en.wikipedia.org/w/index.php?title=Generalized_complex_structure&oldid=1288019306, section Maximal isotropic subbundles > Type, paragraph 1

import Definitions.hex_64.hex_97.Def_GeneralizedComplex_Basic

open Matrix

namespace GeneralizedComplex

theorem genType_le {N : ℕ} (J : Matrix (GIdx N) (GIdx N) ℝ) (hJ : IsGenAlmostComplex J) :
    genType (plusIEigenspace J) ≤ N := by sorry

end GeneralizedComplex
