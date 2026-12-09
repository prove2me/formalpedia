-- Prove2me | Theorems.hex_5a.hex_3a.Thm_RamanujanPetersson_IntersectC_inum_comap_eq_degree_mul_and_inum_pos
-- name    : RamanujanPetersson.IntersectC.inum_comap_eq_degree_mul_and_inum_pos
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:04:37.457825+00:00
-- url     : https://prove2.me/theorems/5a3af949-a44c-5bb2-8ca8-a3bacbee2723
-- title:
--   Intersection numbers on an abelian variety: the projection formula $(\varphi^*D_1\cdots\varphi^*D_g)=\deg\varphi\cdot(D_1\cdots D_g)$ and positivity of $(D^g)$
-- statement:
--   Let $k$ be an algebraically closed field and $A$ an abelian variety over $k$ in the following sense: a group object in the category of schemes over $\operatorname{Spec} k$ whose underlying scheme is integral and proper over $k$. Write $A(k)$ for its group of $k$-points, $t_a\colon A \to A$, $x \mapsto x\,a$ for the right translation by $a \in A(k)$, and let $g \ge 0$ be such that every point of $A$ has height at most $g$ in the specialization order (i.e. $\dim A \le g$).
--
--   *Intersection numbers.* For closed subschemes $D_1, \dots, D_g \subsetneq A$ (given by quasi-coherent ideal sheaves, none with support all of $A$) and $a = (a_1, \dots, a_g) \in A(k)^g$ let $Z(a) = \bigcap_i t_{a_i}^{-1}(D_i)$ be the scheme-theoretic intersection of the translates (ideal sheaf $\sum_i t_{a_i}^{*}\mathcal I_{D_i}$) and $\operatorname{len} Z(a)$ its length (the rank over $k$ of its structure morphism to $\operatorname{Spec} k$). There is a nonempty open $U \subseteq A^g$ such that for every $k$-point $a \in U$ the support of $Z(a)$ is finite and $\operatorname{len} Z(a)$ is a constant $n$; since $A^g$ is irreducible $n$ does not depend on $U$, and the intersection number is $(D_1 \cdots D_g) := n$ (intersection of generic translates). For a morphism $\varphi\colon A \to A$, $\varphi^*D_i$ is the closed subscheme with ideal sheaf the pull-back (comap) of $\mathcal I_{D_i}$, and $\deg\varphi = [K(A) : \varphi^*K(A)]$ if $\varphi$ is dominant and $\deg\varphi = 0$ otherwise.
--
--   Then:
--
--   1. (Projection formula.) For every group homomorphism $\varphi\colon A \to A$ (a morphism of group objects) and $D_1, \dots, D_g$ as above with $\varphi^*D_i \ne A$ for all $i$: $(\varphi^*D_1 \cdots \varphi^*D_g) = \deg\varphi \cdot (D_1 \cdots D_g)$; in particular the left side is $0$ when $\varphi$ is not dominant.
--   2. (Positivity.) Assume moreover that every local ring $\mathcal O_{A,x}$ is a unique factorization domain and that $\dim A = g$ (some point has height $\ge g$). Let $D = \sum_z n_z \overline{\{z\}}$ be a Weil divisor (an algebraic cycle supported on points of codimension one), $D^+$ the effective closed subscheme with ideal sheaf $\prod_z \mathcal I_{\overline{\{z\}}}^{\max(n_z, 0)}$, assume $D^+ \ne A$ and that the translates of $\operatorname{supp} D^+$ separate points: for $k$-points $b \ne b'$ there is $a \in A(k)$ with $b\,a \in \operatorname{supp} D^+$ and $b'a \notin \operatorname{supp} D^+$. Then $(D^+)^g = (D^+ \cdots D^+) > 0$.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_S4_CDPack53`, whose import closure is a library of intersection theory on group varieties built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). `A : Over (Spec (.of k))` with `[GrpObj A] [IsProper A.hom] [IsIntegral A.left]`; homomorphisms are `φ : A ⟶ A` with `[IsMonHom φ]`; $k$-points are morphisms `𝟙_ (Over (Spec (.of k))) ⟶ A` with the group law `*` of `Hom` into a group object (`open MonObj`), and `pt A c` is the image in `A.left` of the closed point of `Spec k` under `c`. Closed subschemes are `A.left.IdealSheafData`, `(D i).comap φ.left` is the pull-back and `.support` the support. `inum A g hdim D hD` = $(D_1 \cdots D_g)$: it is `Classical.choose` of the library theorem `exists_inum` (the open `U` above, with `Zid A D a = ⨆ i, (D i).comap (transl A (a i)).left` = $Z(a)$, `transl A a` = $t_a$ = `𝟙 A * (toUnit A ≫ a)`, `len A J = Scheme.Hom.finrank (J.subschemeι ≫ A.hom) (closed point)`), and the library theorem `inum_unique` shows any nonempty open on which the length is constant gives the same value. `degree f` = `if IsDominant f then degDom f else 0` with `degDom f` = `Module.finrank` of the function field of the source over that of the target via `f`. `AlgebraicCycle A.left ℤ` is Mathlib's; `weilDivisors X` = cycles `D` with `D z ≠ 0 → Order.coheight z = 1`; `effI D` = `∏ᶠ z, primeI z ^ (D z).toNat` with `primeI z` the vanishing ideal of `closure {z}`. The hypotheses are satisfiable: e.g. for an elliptic curve $E$ ($g = 1$, local rings are fields or DVRs), $\varphi = [n]$ and $D = (O)$, part 1 reads $([n]^*(O)) = n^2$ and part 2 applies to $D = (O)$ (take $a = b^{-1}$).
-- source:
--   Classical (projection formula for finite flat morphisms and positivity of self-intersections; cf. Fulton, Intersection Theory, ch. 2, and Mumford, Abelian Varieties); lemmas L35 and L36 of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_24.hex_c1.Def_RPLib_S4_CDPack53

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory
open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB

theorem RamanujanPetersson.IntersectC.inum_comap_eq_degree_mul_and_inum_pos
    {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
    [IsProper A.hom] [IsIntegral A.left] (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g) :
    (∀ (D : Fin g → A.left.IdealSheafData) (hD : ∀ i, (D i).support ≠ ⊤) (φ : A ⟶ A) [IsMonHom φ]
        (hD' : ∀ i, ((D i).comap φ.left).support ≠ ⊤),
        inum A g hdim (fun i => (D i).comap φ.left) hD' = degree φ.left * inum A g hdim D hD) ∧
      ((∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x)) →
        (∃ x : A.left, (g : ℕ∞) ≤ Order.height x) →
        ∀ (D : AlgebraicCycle A.left ℤ), D ∈ weilDivisors A.left →
        ∀ (hE : (effI D).support ≠ ⊤),
        (∀ b b' : 𝟙_ (Over (Spec (.of k))) ⟶ A, b ≠ b' → ∃ a,
          pt A (b * a) ∈ ((effI D).support : Set A.left) ∧
            pt A (b' * a) ∉ ((effI D).support : Set A.left)) →
        0 < inum A g hdim (fun _ => effI D) (fun _ => hE)) := by
  sorry
