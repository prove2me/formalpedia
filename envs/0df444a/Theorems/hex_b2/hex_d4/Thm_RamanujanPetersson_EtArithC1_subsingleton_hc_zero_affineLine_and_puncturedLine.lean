-- Prove2me | Theorems.hex_b2.hex_d4.Thm_RamanujanPetersson_EtArithC1_subsingleton_hc_zero_affineLine_and_puncturedLine
-- name    : RamanujanPetersson.EtArithC1.subsingleton_hc_zero_affineLine_and_puncturedLine
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:24:42.353453+00:00
-- url     : https://prove2.me/theorems/b2d42866-9893-5ab8-918e-ee0469219743
-- title:
--   Lisse étale sheaves on the affine line and on punctured affine lines have vanishing compactly supported $H^0$
-- statement:
--   All sheaves are étale sheaves of $\Lambda$-modules, for a commutative ring $\Lambda$. A sheaf $G$ on a scheme $X$ is lisse if every point of $X$ lies in the image of an étale morphism $V \to X$ such that the pull-back $G|_V$ is isomorphic to the constant sheaf on $V$ with value a finitely generated $\Lambda$-module. For a field $k$ let $\mathbb P^1_k = \operatorname{Proj} k[X_0, X_1]$. For an open immersion $j\colon U \to \mathbb P^1_k$ and a sheaf $G$ on $U$, the compactly supported cohomology is computed with the compactification $U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$:
--
--   $$H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G) = \operatorname{Ext}^n(\Lambda_{\mathbb P^1_k}, j_! G),$$
--
--   where $j_!$ is extension by zero and $\Lambda_{\mathbb P^1_k}$ is the constant sheaf (Ext in the abelian category of étale sheaves of $\Lambda$-modules on $\mathbb P^1_k$).
--
--   1. Let $k$ be an algebraically closed field and $j\colon \mathbb A^1_k = \operatorname{Spec} k[T] \to \mathbb P^1_k$ the standard affine chart $t \mapsto [1 : t]$. Then $H^0_c(\mathbb A^1_k, G) = 0$ for every lisse sheaf $G$ on $\mathbb A^1_k$.
--   2. Let $k$ be a field, $g \in k[T]$, $K$ an algebraically closed field that is a $k$-algebra, $\bar g \in K[T]$ the image of $g$, and $U = \operatorname{Spec} K[T]_{\bar g} = \mathbb A^1_K \setminus Z(\bar g)$, embedded in $\mathbb P^1_K$ by $\operatorname{Spec} K[T]_{\bar g} \to \mathbb A^1_K \to \mathbb P^1_K$ (the localization map followed by the chart of 1.). Assume that $K[T]_{\bar g}$ is an integrally closed Noetherian domain (this holds exactly when $g \neq 0$). Then $H^0_c(U, G) = 0$ for every lisse sheaf $G$ on $U$.
--
--   In both cases $\infty = [0 : 1]$ lies outside $U$, and the vanishing says that a lisse sheaf on a punctured line has no nonzero section with compact support.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtArithC1_013`, whose import closure is a library of étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse Λ G` = for every point `x` there are an étale `V : X.Etale`, a point `v` of `V` over `x`, a `Λ`-module `M` with `Module.Finite Λ M` and an isomorphism `(pull V.hom Λ).obj G ≅ constSh Λ V.left M` (pull-back to `V` and the constant sheaf); `P1 k` = `Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)`; `chartA1 k : Spec k[X] ⟶ P1 k` = the chart $t \mapsto [1 : t]$ onto the basic open $D_+(X_0)$; `AK K g` = `Localization.Away (g.map (algebraMap k K))`; `jA K G` = `Spec.map (algebraMap K[X] (Localization.Away G)) ≫ chartA1 K`; `CurveHn.P1.cptOf j` = the compactification (`Cpt`) of `j ≫ P1.toSpecK k` with `P = Z = P1 k`, `j`, `i = 𝟙` and `fbar` the structure map `P1 k ⟶ Spec k`; for a compactification `c`, `c.Hc Λ S G n` = `H Λ ((c.ext Λ).obj (cut Λ S G)) n`, where `c.ext Λ = lsh c.j Λ ⋙ push c.i Λ` is $i_* j_!$, `cut Λ Set.univ G` is isomorphic to `G`, and `H Λ F n` is `Abelian.Ext` of degree `n` from the constant sheaf `Λ` to `F`. `Subsingleton` of the group $H^0_c$ means that it is zero. The hypotheses are satisfiable (e.g. $k = K$ the algebraic closure of $\mathbb Q$, $\Lambda = \mathbb Z/2$, $g = T$ and $G$ a constant sheaf $\Lambda^n$), so the statement is not vacuous.
-- source:
--   A. Grothendieck et al., SGA 4, Exposé XVII (cohomology with compact support) and SGA 1, Exposé V (étale fundamental group); P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I; lemma C1 (degree 0) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_65.hex_6d.Def_RPLib_FX_EtArithC1_013
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPi1Punct

theorem RamanujanPetersson.EtArithC1.subsingleton_hc_zero_affineLine_and_puncturedLine :
    (∀ (k : Type) [Field k] [IsAlgClosed k] (Λ : Type) [CommRing Λ]
        (G : EtSh Λ (Spec (CommRingCat.of k[X]))), IsLisse Λ G →
      Subsingleton ((CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).Hc Λ Set.univ G 0)) ∧
    (∀ (k : Type) [Field k] (g : k[X]) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K]
        [IsDomain (AK K g)] [IsIntegrallyClosed (AK K g)] [IsNoetherianRing (AK K g)] (Λ : Type) [CommRing Λ]
        (G : EtSh Λ (Spec (CommRingCat.of (AK K g)))), IsLisse Λ G →
      Subsingleton ((CurveHn.P1.cptOf (jA K (g.map (algebraMap k K)))).Hc Λ Set.univ G 0)) := by
  sorry
