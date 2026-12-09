-- Prove2me | Theorems.hex_c9.hex_e6.Thm_RamanujanPetersson_EtSpecial_spMap_bijective_of_lisseAt_closedPoint
-- name    : RamanujanPetersson.EtSpecial.spMap_bijective_of_lisseAt_closedPoint
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:28:24.4598+00:00
-- url     : https://prove2.me/theorems/c9e6956e-ab2f-54cd-b1c0-e18e22299543
-- title:
--   Specialization maps of étale sheaves locally constant at a closed point are bijective
-- statement:
--   Let $k$ be an algebraically closed field, $A$ a finitely generated $k$-algebra which is an integral domain, $X = \operatorname{Spec} A$ with generic point $\eta$, $t \in X$ a closed point, and $\Lambda$ a commutative ring. Let $F$ be a sheaf of $\Lambda$-modules on the small étale site of $X$ which is locally constant at $t$: there are an étale morphism $h\colon Y \to X$, a point $y \in Y$ with $h(y) = t$ and a $\Lambda$-module $M$ such that $h^*F$ is isomorphic to the constant sheaf with value $M$ on $Y$. Let $\bar t$ and $\bar\eta$ be the geometric points of $X$ over $t$ and $\eta$ given by separable closures of the residue fields $\kappa(t)$ and $\kappa(\eta) = \operatorname{Frac} A$, and let $\operatorname{sp}\colon \bar\eta \to \bar t$ be the specialization morphism of geometric points (a morphism of points of the étale site: it sends each lift of $\bar t$ to an étale $X$-scheme to a lift of $\bar\eta$ to the same scheme, determined by a chosen prime over $t$ of the integral closure of $A$ in a separable closure of $\operatorname{Frac} A$). Then the specialization map of stalks
--
--   $$\operatorname{sp}^*\colon F_{\bar t} \longrightarrow F_{\bar\eta}$$
--
--   is bijective, i.e. an isomorphism of $\Lambda$-modules.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtArithB1_009`, whose import closure is a library of étale sheaf theory built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = `Sheaf X.smallEtaleTopology (ModuleCat Λ)`; `LisseAt Λ F x` = `∃ (Y : Scheme) (h : Y ⟶ X) (_ : Etale h) (y : Y), h y = x ∧ ∃ M : ModuleCat Λ, Nonempty ((pull h Λ).obj F ≅ constSh Λ Y M)`, where `pull h Λ` is the pull-back of étale sheaves along `h` (`Functor.sheafPullback`) and `constSh Λ Y M` = `(constantSheaf Y.smallEtaleTopology (ModuleCat Λ)).obj M`; `geomPtAt x` is the geometric point `Spec (SeparableClosure κ(x)) ⟶ X`, regarded as a point (`GrothendieckTopology.Point`) of the small étale site, and `stalk Λ F x` is the fibre of `F` at it; `GenBr.genPt A` = the generic point `⊥` of `Spec A`; `spEta k A t ht : (geomPtAt (GenBr.genPt A)).point ⟶ (geomPtAt t).point` is the specialization morphism of points (a `GrothendieckTopology.Point.Hom`, i.e. a natural map from the fibre functor of $\bar t$ to that of $\bar\eta$), built from a chosen prime over `t` of `integralClosure A Ω` ($\Omega$ a separable closure of $\operatorname{Frac} A$) and the canonical identification of $\operatorname{Spec}\Omega$ with $\bar\eta$; and `spMap k A t ht F` = `(GrothendieckTopology.Point.Hom.sheafFiber (spEta k A t ht)).app F : stalk Λ F t ⟶ stalk Λ F (GenBr.genPt A)`, a morphism in `ModuleCat Λ` whose `.hom` is the underlying linear map. The hypothesis is satisfiable: every lisse (étale locally constant) sheaf, in particular every constant sheaf, is locally constant at every point (library lemma `IsLocConst.lisseAt`).
-- source:
--   SGA 4, Exposé VIII (stalks and specialization maps of étale sheaves); SGA 1, Exposé V; step S4-EtSpecial (COSP-LISSE) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_2e.hex_3f.Def_RPLib_FX_EtArithB1_009

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSpecial

theorem RamanujanPetersson.EtSpecial.spMap_bijective_of_lisseAt_closedPoint
    (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
    (Λ : Type) [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : LisseAt Λ F t) :
    Function.Bijective (spMap k A t ht F).hom := by
  sorry
