-- Prove2me | Theorems.hex_76.hex_e5.Thm_HarrowThesis_DualPairs_eq_5_3
-- name    : HarrowThesis.DualPairs.eq_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:13:13.966289+00:00
-- url     : https://prove2.me/theorems/76e5e273-e75e-5064-8e0c-990cd76b1e2e
-- title:
--   Eq. (5.3) — every unitary representation is ⊕_λ V_λ ⊗ Hom(V_λ, V)^G via the canonical map
-- statement:
--   Let $(R,V)$ be a finite-dimensional unitary representation of a group $G$ and $\hat G$ a complete set of inequivalent irreps $(r_\lambda,V_\lambda)$ of $G$. Then the canonical map $\varphi:\bigoplus_{\lambda\in\hat G}V_\lambda\otimes\mathrm{Hom}(V_\lambda,V)^G\to V$, $\varphi(a\otimes f)=f(a)$, is an isomorphism of representations of $G$ (with $G$ acting by $r_\lambda(g)\otimes I$ on the $\lambda$-th summand), i.e.
--   $$V\overset{G}{\cong}\bigoplus_{\lambda\in\hat G}V_\lambda\otimes\mathrm{Hom}(V_\lambda,V)^G.$$
--
--   Differences from the source:
--   - encoding: $V\overset{G}{\cong}\bigoplus_\lambda V_\lambda\otimes\mathrm{Hom}(V_\lambda,V)^G$ realised by the canonical map $\varphi(a\otimes f)=f(a)$ → $\varphi$ is bijective and $\varphi(r_\lambda(g)a\otimes f)=R(g)\varphi(a\otimes f)$ on every summand; reason: p. 116 defines $\overset{G}{\cong}$ by an invertible element of $\mathrm{Hom}^G$, and p. 117 names $\varphi$ as the isomorphism; equivariance on pure tensors of each summand determines it by linearity.
--   - encoding: $\hat G$ a complete set of inequivalent irreps → any family $(r_i,U_i)_{i\in\iota}$ of unitary irreps on finite-dimensional inner product spaces, pairwise inequivalent, with every unitary irrep equivalent to one of them; reason: this is the definition of $\hat G$ on p. 117 with the thesis's standing convention that representations are unitary and finite dimensional.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (5.3) (unnumbered, §5.2.1, PDF 117), p. 117

import Mathlib
import Definitions.hex_c5.hex_88.Def_HarrowThesis_DualPairs_RepBasics

open scoped TensorProduct

namespace HarrowThesis.DualPairs

/-- **Eq. (5.3)** (Harrow, arXiv:quant-ph/0512255v1, §5.2.1, p. 117). Let `(R, V)` be a
finite-dimensional unitary representation of a group `G` and `Ĝ = (r i, U i)_{i ∈ ι}` a complete
set of inequivalent unitary irreps of `G`. Then the canonical map
`φ : ⊕_{i ∈ ι} U_i ⊗ Hom(U_i, V)^G → V`, `φ(a ⊗ f) = f(a)`, is a linear isomorphism, and it is
`G`-equivariant when `G` acts on `U_i ⊗ Hom(U_i, V)^G` by `r_i(g) ⊗ I`; that is,
`V ≅_G ⊕_{λ∈Ĝ} V_λ ⊗ Hom(V_λ, V)^G`. -/
theorem eq_5_3 {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (R : Representation ℂ G V) (hR : IsUnitaryRep R)
    {ι : Type*} [DecidableEq ι] (U : ι → Type) [∀ i, NormedAddCommGroup (U i)]
    [∀ i, InnerProductSpace ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)]
    (r : ∀ i, Representation ℂ G (U i)) (hr : IsCompleteIrrepFamily U r) :
    Function.Bijective (isotypicMap R U r) ∧
      ∀ (g : G) (i : ι) (a : U i) (f : homInv (r i) R),
        isotypicMap R U r (DirectSum.of (fun i => U i ⊗[ℂ] homInv (r i) R) i (r i g a ⊗ₜ f)) =
          R g (isotypicMap R U r (DirectSum.of (fun i => U i ⊗[ℂ] homInv (r i) R) i (a ⊗ₜ f))) := by sorry

end HarrowThesis.DualPairs
