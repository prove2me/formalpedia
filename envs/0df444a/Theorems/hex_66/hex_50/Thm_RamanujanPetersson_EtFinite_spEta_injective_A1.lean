-- Prove2me | Theorems.hex_66.hex_50.Thm_RamanujanPetersson_EtFinite_spEta_injective_A1
-- name    : RamanujanPetersson.EtFinite.spEta_injective_A1
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:55:38.787465+00:00
-- url     : https://prove2.me/theorems/6650cf0b-c5ee-5824-be31-713302176f7f
-- title:
--   Specialization maps of an étale sheaf on $\mathbb{A}^1_k$ with $H^0_c = 0$ are injective
-- statement:
--   Let $k$ be an algebraically closed field, $\Lambda$ a commutative ring, $\mathbb{A}^1_k = \operatorname{Spec} k[T]$ with generic point $\eta$, and $H$ a sheaf of $\Lambda$-modules on the small étale site of $\mathbb{A}^1_k$. Assume that the compactly supported cohomology $H^0_c(\mathbb{A}^1_k, H)$ vanishes, computed with the compactification $\mathbb{A}^1_k \subset \mathbb{P}^1_k \to \operatorname{Spec} k$, i.e. $H^0_c(\mathbb{A}^1_k, H) = \operatorname{Hom}(\Lambda_{\mathbb{P}^1_k}, j_! H) = H^0(\mathbb{P}^1_k, j_! H)$ for the open immersion $j\colon \mathbb{A}^1_k \to \mathbb{P}^1_k$. Then for every closed point $x$ of $\mathbb{A}^1_k$ the specialization map $\mathrm{sp}\colon H_{\bar x} \to H_{\bar\eta}$, from the stalk at the geometric point $\bar x$ over $x$ to the stalk at a geometric generic point $\bar\eta$, is injective.
--
--   (No local constancy of $H$ is assumed. The vanishing of $H^0_c$ alone excludes nonzero sections whose support is nowhere dense, and a germ at $\bar x$ that dies at $\bar\eta$ would give such a section.)
--
--   **Formalization Note**: The statement imports the published Definitions files `Definitions.Def_RPLib_FX_EtFinite_004` and `Definitions.Def_RPLib_FX_Lisse2D_029`. Their import closures share a common base and together form a library of étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `A1 k` = `Spec (CommRingCat.of k[X])`; `A1.cpt k` = the compactification of `A1 k ⟶ Spec k` by the open chart `chartA1 k : A1 k ⟶ P1 k` of the projective line `P1 k = Proj k[X_0, X_1]` (closed immersion the identity of `P1 k`, proper map `P1 k ⟶ Spec k`); `HcZero c H` = `Subsingleton (c.Hc Λ Set.univ H 0)`, where `c.Hc Λ Set.univ H 0` is `Abelian.Ext` of degree $0$ from the constant sheaf $\Lambda_P$ to $i_* j_! H$ (`j_!` = the left adjoint `lsh` of the restriction along the open immersion); `geomPtAt y` = the geometric point `Spec (SeparableClosure κ(y)) ⟶ X` over `y`, and `(geomPtAt y).point` the corresponding point of the étale topos (a `GrothendieckTopology.Point` of `X.smallEtaleTopology`, whose fibre functor is the stalk at the geometric point). `spEta k A t ht : (geomPtAt (GenBr.genPt A)).point ⟶ (geomPtAt t).point`, for a finite type, integrally closed, noetherian `k`-domain `A` and a closed point `t` of `Spec A` (`GenBr.genPt A` is the generic point of `Spec A`), is the library's specialization morphism of points from the geometric generic point to the geometric point over `t`: the composite `etaS ≫ spT`, where `etaS` identifies the geometric generic point with `Spec Ω` for a separable closure $\Omega$ of the fraction field of `A`, and `spT` is the morphism induced by a chosen prime of the integral closure of `A` in $\Omega$ lying over `t`. For a morphism of points `φ : p ⟶ q`, `GrothendieckTopology.Point.Hom.sheafFiber φ` is the induced natural transformation from the fibre functor at `q` to the fibre functor at `p`, so its component at `H` is the specialization map $\mathrm{sp}\colon H_{\bar x} \to H_{\bar\eta}$ (here `A = k[X]`, `t = x`, `ht = hx : IsClosed {x}`); the conclusion says that its underlying function is injective. The statement is not vacuous: for the constant sheaf $\Lambda$ the hypothesis holds (a section of $j_!\Lambda$ on the connected $\mathbb{P}^1_k$ vanishes at $\infty$, hence everywhere), and the hypothesis is essential: for $\Lambda \neq 0$ the skyscraper sheaf $x_*\Lambda$ has $H_{\bar x} = \Lambda \neq 0$ and $H_{\bar\eta} = 0$, so `sp` is not injective, and indeed $H^0_c(\mathbb{A}^1_k, x_*\Lambda) = \Lambda \neq 0$.
-- source:
--   SGA 4, Exposé VIII (stalks and specialization maps) and Exposé XVII (cohomology with compact support); lemma R27 item (5) (SP-INJ) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_22.hex_c5.Def_RPLib_FX_EtFinite_004
import Definitions.hex_f3.hex_d2.Def_RPLib_FX_Lisse2D_029

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
open RamanujanPetersson.EtFinite

theorem RamanujanPetersson.EtFinite.spEta_injective_A1
    (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] (x : A1 k)
    (hx : IsClosed ({x} : Set (A1 k))) (H : EtSh Λ (A1 k)) (h : HcZero (A1.cpt k) H) :
    Function.Injective ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k (Polynomial k) x hx)).app H).hom := by
  sorry
