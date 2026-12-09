-- Prove2me | Theorems.hex_b1.hex_b8.Thm_RamanujanPetersson_EtArtinVan_subsingleton_H_affineLine_of_isLisse
-- name    : RamanujanPetersson.EtArtinVan.subsingleton_H_affineLine_of_isLisse
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:11:04.992576+00:00
-- url     : https://prove2.me/theorems/b1b85985-4dd7-5517-8a33-df6b2e53618b
-- title:
--   Artin vanishing on the affine line: $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and every lisse étale sheaf $G$, $k$ an algebraic closure of a finite field
-- statement:
--   Let $\mathbb{F}$ be a finite field and let $k$ be an algebraically closed field that is algebraic over $\mathbb{F}$ (so $k$ is an algebraic closure of $\mathbb{F}$). Let $\ell$ be a prime with $\ell \neq 0$ in $k$, let $m \ge 0$, and let $\Lambda$ be a commutative ring with $\ell^m \cdot \Lambda = 0$. Let $\mathbb{A}^1_k = \operatorname{Spec} k[X]$ and let $G$ be a lisse sheaf of $\Lambda$-modules on the small étale site of $\mathbb{A}^1_k$: for every point $x$ of $\mathbb{A}^1_k$ there are an étale morphism $U \to \mathbb{A}^1_k$, a point $v \in U$ over $x$ and a finitely generated $\Lambda$-module $M$ such that the pullback $G|_U$ is isomorphic to the constant sheaf $M_U$. Write
--
--   $$H^n(\mathbb{A}^1_k, G) = \operatorname{Ext}^n(\underline{\Lambda}, G),$$
--
--   the Ext group in the abelian category of étale sheaves of $\Lambda$-modules on $\mathbb{A}^1_k$, where $\underline{\Lambda}$ is the constant sheaf with value $\Lambda$; this is the étale cohomology of $G$. Then
--
--   $$H^n(\mathbb{A}^1_k, G) = 0 \quad \text{for every } n \ge 2.$$
--
--   (This is the lisse case of the theorem that an affine curve over an algebraically closed field has cohomological dimension $1$ for torsion sheaves. For $n \ge 3$ the vanishing for every sheaf killed by $\ell^m$ is the published theorem `AlgebraicGeometry.Scheme.etale_cohomology_affineLine_of_isAlgClosed`; the content here is $n = 2$. The proof trivialises $G$ on a finite Galois cover $\operatorname{Spec} B \to \mathbb{A}^1_k$, with $B$ the integral closure of $k[X]$ in a finite Galois extension of $k(X)$, and shows $H^2(\operatorname{Spec} B, \Lambda) = 0$: the class group of $B$ is $\ell$-divisible (it is a quotient of the group of $k$-points of a Jacobian, which is divisible), and the Brauer group of a function field of a curve over $k$ vanishes. A trace surjection and the right exactness of $H^2$ on $\mathbb{A}^1_k$ then give $H^2(\mathbb{A}^1_k, G) = 0$.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtArtinVan_029`, whose import closure is a library of étale sheaf theory, curves and Jacobians built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = `Sheaf X.smallEtaleTopology (ModuleCat Λ)`; `H Λ G n` = `Abelian.Ext (unitSh Λ X) G n`, where `unitSh Λ X` = `constSh Λ X (ModuleCat.of Λ Λ)` and `constSh Λ X M` = `(constantSheaf X.smallEtaleTopology (ModuleCat Λ)).obj M` (the same Ext group as in the published theorem `AlgebraicGeometry.Scheme.etale_cohomology_affineLine_of_isAlgClosed`, which treats constant coefficients); `IsLisse Λ G` = `∀ x, ∃ (U : X.Etale) (v : U.left), U.hom v = x ∧ ∃ M : ModuleCat Λ, Module.Finite Λ M ∧ Nonempty ((pull U.hom Λ).obj G ≅ constSh Λ U.left M)`, where `pull f Λ` is the sheaf pullback along the functor of small étale sites induced by `f`. The finite field is `Fp` (`[Fintype Fp]`), `k` is algebraic over it (`[Algebra.IsAlgebraic Fp k]`), and the conclusion `Subsingleton (H Λ G n)` says that the group is zero. The statement is not vacuous: $k$ = `AlgebraicClosure (ZMod p)`, $\ell \neq p$, $\Lambda = \mathbb{Z}/\ell$ and $G = \underline{\Lambda}$ (lisse with $U = \mathbb{A}^1_k$) satisfy all hypotheses, and so does every locally constant sheaf of finite $\Lambda$-modules, e.g. the pushforward of $\underline{\Lambda}$ along a finite étale cover of $\mathbb{A}^1_k$ (Artin-Schreier).
-- source:
--   SGA 4, Exposé IX, §4 (cohomology of curves: Picard group, Brauer group) and Exposé X, §5 (cohomological dimension of affine curves); J. S. Milne, Étale Cohomology, Princeton (1980), Chapter V, §1; lemma O3-LISSE of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_15.hex_7a.Def_RPLib_FX_EtArtinVan_029
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArtinVan

theorem RamanujanPetersson.EtArtinVan.subsingleton_H_affineLine_of_isLisse
    (Fp : Type) [Field Fp] [Fintype Fp] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fp k]
    [Algebra.IsAlgebraic Fp k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
    (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (G : EtSh Λ (Spec (CommRingCat.of (Polynomial k)))) (hG : IsLisse Λ G) (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (H Λ G n) := by
  sorry
