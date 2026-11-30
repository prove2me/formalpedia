-- Prove2me | Theorems.hex_55.hex_05.Thm_AlgebraicGeometry_Scheme_artinSchreierSheaf_sheafFiber_linearEquiv_galois
-- name    : AlgebraicGeometry.Scheme.artinSchreierSheaf_sheafFiber_linearEquiv_galois
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-11-28T01:56:05.986966+00:00
-- url     : https://prove2.me/theorems/55056073-a7cb-5944-a443-86ddce35830c
-- title:
--   Geometric stalks of the Artin–Schreier sheaf $g^*\mathcal{L}_\psi$ are free of rank one, and $\tau$ acts on them by $\psi(y - \tau y)$
-- statement:
--   Let $\mathbb{F}_q$ be a finite field with $q$ elements, let $\Lambda$ be a commutative ring and let $\psi\colon (\mathbb{F}_q, +) \to (\Lambda, \cdot)$ be an additive character. Let $B_0 \subseteq \mathbb{F}_q[X]$ be the subalgebra of polynomials invariant under every translation $X \mapsto X + c$ ($c \in \mathbb{F}_q$); it is $\mathbb{F}_q[T]$ with $T = X^q - X$, so $\pi\colon Y = \operatorname{Spec} \mathbb{F}_q[X] \to \mathbb{A}^1 = \operatorname{Spec} B_0$ is the Artin–Schreier covering $x \mapsto x^q - x$, a finite étale Galois covering with group $\mathbb{F}_q$ acting by translations. For an étale $U \to \mathbb{A}^1$ put $U_Y = U \times_{\mathbb{A}^1} Y$ (étale over $\mathbb{A}^1$ through $\pi$) and let $t_c\colon U_Y \to U_Y$ be the deck transformation $1 \times (X \mapsto X + c)$. The Artin–Schreier sheaf $\mathcal{L}_\psi$ is the étale sheaf of $\Lambda$-modules on $\mathbb{A}^1$ whose sections over $U$ are the sections $s$ of the constant sheaf $\underline{\Lambda}$ over $U_Y$ with $t_c^* s = \psi(c)\, s$ for every $c \in \mathbb{F}_q$.
--
--   Let $S$ be a scheme and $g\colon S \to \mathbb{A}^1$ a morphism (a function $f = g^* T$ on $S$ together with an $\mathbb{F}_q$-structure), let $\bar s\colon \operatorname{Spec} \Omega \to S$ be a geometric point ($\Omega$ separably closed), let $f(\bar s) \in \Omega$ be the image of $T$ under $(g \circ \bar s)^\sharp\colon B_0 \to \Omega$, and let $y \in \Omega$ satisfy $y^q - y = f(\bar s)$. Then there is a $\Lambda$-linear isomorphism
--
--   $$e\colon (g^*\mathcal{L}_\psi)_{\bar s} \xrightarrow{\ \sim\ } \Lambda$$
--
--   such that for every automorphism $\tau$ of $\operatorname{Spec} \Omega$ over $S$ and every $c \in \mathbb{F}_q$ with $c = y - \tau^\sharp(y)$ in $\Omega$, every étale $U \to S$, every two $S$-morphisms $a, b\colon \operatorname{Spec} \Omega \to U$ with $b = a \circ \tau$, and every section $z \in (g^*\mathcal{L}_\psi)(U)$,
--
--   $$e(z_b) = \psi(c)\, e(z_a),$$
--
--   where $z_a \in (g^*\mathcal{L}_\psi)_{\bar s}$ is the germ of $z$ along $a$. (A root $y$ always exists, and for each $\tau$ the element $y - \tau^\sharp(y)$ is a root of $X^q - X$, so it lies in $\mathbb{F}_q$.)
--
--   Role: this is the stalk description of the Artin–Schreier sheaves $\mathcal{L}_\psi(f) = g^*\mathcal{L}_\psi$: every geometric stalk is free of rank one, and the automorphisms of the geometric point act on it through $\psi$ of the Artin–Schreier cocycle $y - \tau(y)$; for Frobenius elements this gives the trace function $\psi(\pm\operatorname{Tr} f(x))$ used for exponential sums.
--
--   **Formalization Note**: $\mathbb{A}^1$ is `Spec (.of B0)` with `B0 : Subalgebra Fq Fq[X]` pinned by `hB0` (`P ∈ B0 ↔ ∀ c, P.comp (X + C c) = P`), and $\pi$ is `Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X]))`, whose étaleness (true for the Artin–Schreier covering) is the instance argument `hπ`. $U_Y$ is `(MorphismProperty.Over.map ⊤ hπ).obj ((MorphismProperty.Over.pullback π).obj U)` and `t c U` is the deck transformation, pinned by `ht` through the two pullback projections. The sheaf $\mathcal{L}_\psi$ is `L0`, given with an injective (`hι0`) map of presheaves `ι0` into $U \mapsto \underline{\Lambda}(U_Y)$ (the constant sheaf `constantSheaf … (ModuleCat.of Λ Λ)` on the small étale site of $\mathbb{A}^1$, evaluated at $U_Y$) whose image over each $U$ is pinned by `hL0` to the sections with $t_c^* s = \psi(c) s$ (multiplication by $\psi(c)$ written as the constant-sheaf map of `ψ c • LinearMap.id`); this determines `L0` (with `ι0`) up to unique isomorphism. The pullback $g^*$ is `E.sheafPullback` for the base-change functor `E = MorphismProperty.Over.pullback g` of small étale sites (`hE`); its existence conditions (continuity of `E` and a left adjoint of the pushforward), which hold for every `g`, are instance arguments. The stalk at $\bar s$ is `(Scheme.pointSmallEtale p).sheafFiber`, and the germ of `z` along a lift `a : Over.mk p ⟶ U` of `p` is `toPresheafFiber U a _ z`. For a morphism `φ : Spec (.of R) ⟶ Spec (.of R')` of affine schemes, $\varphi^\sharp$ is `(Spec.preimage φ).hom : R' →+* R`; $f(\bar s)$ is the image of the element of `B0` with underlying polynomial $X^q - X$ (`hy`), and $c$ is read in $\Omega$ through `algebraMap Fq B0`. All types are in `Type` (universe 0).
-- source:
--   P. Deligne, Applications de la formule des traces aux sommes trigonométriques, in SGA 4½, Lecture Notes in Math. 569, §1 (the Lang torsor and the Artin–Schreier sheaves L_ψ); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116, Chapter 4

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

theorem AlgebraicGeometry.Scheme.artinSchreierSheaf_sheafFiber_linearEquiv_galois
    (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
    (B0 : Subalgebra Fq Fq[X]) (hB0 : ∀ P : Fq[X], P ∈ B0 ↔ ∀ c : Fq, P.comp (X + C c) = P)
    [hπ : Etale (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X])))]
    (t : ∀ (_ : Fq) (U : (Spec (.of B0)).Etale),
      (MorphismProperty.Over.map (P := @Etale) ⊤ hπ).obj
          ((MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤)
            (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X])))).obj U) ⟶
        (MorphismProperty.Over.map (P := @Etale) ⊤ hπ).obj
          ((MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤)
            (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X])))).obj U))
    (ht : ∀ (c : Fq) (U : (Spec (.of B0)).Etale),
      (t c U).left ≫ pullback.fst U.hom (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X]))) =
          pullback.fst U.hom (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X]))) ∧
        (t c U).left ≫ pullback.snd U.hom (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X]))) =
          pullback.snd U.hom (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X]))) ≫
            Spec.map (CommRingCat.ofHom (Polynomial.compRingHom (X + C c))))
    (L0 : Sheaf (Spec (.of B0)).smallEtaleTopology (ModuleCat.{0} Λ))
    (ι0 : L0.obj ⟶ (MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤)
        (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X])))).op ⋙
        (MorphismProperty.Over.map (P := @Etale) ⊤ hπ).op ⋙
        ((constantSheaf (Spec (.of B0)).smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ)).obj)
    (hι0 : ∀ U, Function.Injective (ι0.app U).hom)
    (hL0 : ∀ (U : (Spec (.of B0)).Etale) s, s ∈ LinearMap.range (ι0.app (op U)).hom ↔
      ∀ c : Fq,
        (((constantSheaf (Spec (.of B0)).smallEtaleTopology (ModuleCat.{0} Λ)).obj
            (ModuleCat.of Λ Λ)).obj.map (t c U).op).hom s =
          (((constantSheaf (Spec (.of B0)).smallEtaleTopology (ModuleCat.{0} Λ)).map
            (ModuleCat.ofHom (ψ c • LinearMap.id))).hom.app _).hom s)
    (S : Scheme.{0}) (g : S ⟶ Spec (.of B0))
    (E : (Spec (.of B0)).Etale ⥤ S.Etale) (hE : E = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) g)
    [E.IsContinuous (Spec (.of B0)).smallEtaleTopology S.smallEtaleTopology]
    [(E.sheafPushforwardContinuous (ModuleCat.{0} Λ) (Spec (.of B0)).smallEtaleTopology
      S.smallEtaleTopology).IsRightAdjoint]
    (Ω : Type) [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ S) (y : Ω)
    (hy : ∀ T : B0, (T : Fq[X]) = X ^ Fintype.card Fq - X →
      y ^ Fintype.card Fq - y = (Spec.preimage (p ≫ g)).hom T) :
    ∃ e : ((Scheme.pointSmallEtale p).sheafFiber (A := ModuleCat.{0} Λ)).obj
        ((E.sheafPullback (ModuleCat.{0} Λ) (Spec (.of B0)).smallEtaleTopology S.smallEtaleTopology).obj L0) ≃ₗ[Λ] Λ,
      ∀ (τ : Spec (.of Ω) ⟶ Spec (.of Ω)), τ ≫ p = p →
        ∀ c : Fq, (Spec.preimage (p ≫ g)).hom (algebraMap Fq B0 c) = y - (Spec.preimage τ).hom y →
        ∀ (U : S.Etale) (a b : Over.mk p ⟶ (Scheme.Etale.forget _).obj U), b.left = τ ≫ a.left →
        ∀ z, e ((Scheme.pointSmallEtale p).toPresheafFiber U b
            ((E.sheafPullback (ModuleCat.{0} Λ) (Spec (.of B0)).smallEtaleTopology S.smallEtaleTopology).obj L0).obj z) =
          ψ c * e ((Scheme.pointSmallEtale p).toPresheafFiber U a
            ((E.sheafPullback (ModuleCat.{0} Λ) (Spec (.of B0)).smallEtaleTopology S.smallEtaleTopology).obj L0).obj z) := by
  sorry
