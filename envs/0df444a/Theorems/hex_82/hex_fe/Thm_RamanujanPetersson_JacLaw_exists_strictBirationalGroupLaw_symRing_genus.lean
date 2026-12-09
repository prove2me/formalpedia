-- Prove2me | Theorems.hex_82.hex_fe.Thm_RamanujanPetersson_JacLaw_exists_strictBirationalGroupLaw_symRing_genus
-- name    : RamanujanPetersson.JacLaw.exists_strictBirationalGroupLaw_symRing_genus
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:45:52.873147+00:00
-- url     : https://prove2.me/theorems/82fea7a4-23a7-5900-be43-2c8a710398da
-- title:
--   Weil's birational group law on the symmetric power of a curve: a dense open of $C^{(g)}$, $g$ the genus, carries a strict birational group law
-- statement:
--   Let $K$ be an algebraically closed field and let $F/K$ be a function field in one variable, given as a finite separable extension of the rational function field $K(x)$. Let $C$ be the smooth projective curve over $K$ with function field $F$ and let $g$ be its genus. Let $B \subseteq F$ be the integral closure of $K[x]$ in $F$, the coordinate ring of the smooth affine curve $C_0 = \operatorname{Spec} B$ (the complement in $C$ of the poles of $x$), and let
--
--   $$S_g = \bigl(B \otimes_K \cdots \otimes_K B\bigr)^{\mathfrak S_g}$$
--
--   be the ring of invariants of the symmetric group $\mathfrak S_g$ acting on the $g$-fold tensor power of $B$ by permuting the factors. Then $\operatorname{Spec} S_g = C_0^{(g)}$ is the $g$-th symmetric power of $C_0$, an affine open subscheme of $C^{(g)}$ whose $K$-points are the effective divisors of degree $g$ on $C$ supported on $C_0$.
--
--   **Theorem.** There is a nonzero $u_0 \in S_g$ such that the basic open subscheme $X = D(u_0) = \operatorname{Spec} S_g[1/u_0]$ (dense in $C_0^{(g)}$, as $S_g$ is a domain) carries a *strict birational group law* over $K$: an open subscheme $\Omega \subseteq X \times_K X$ and a morphism $m \colon \Omega \to X$, written $(x, y) \mapsto xy$, such that
--
--   1. the two morphisms $\Phi, \Psi \colon \Omega \to X \times_K X$, $\Phi(x, y) = (x, xy)$ and $\Psi(x, y) = (xy, y)$, are open immersions;
--   2. every closed point $a$ of $X$ is the first coordinate of some closed point of $\Omega$, and every closed point $b$ of $X$ is the second coordinate of some closed point of $\Omega$;
--   3. $m$ is associative on closed points: $(ab)c = a(bc)$ whenever $(a, b)$, $(b, c)$, $(ab, c)$ and $(a, bc)$ are closed points of $\Omega$.
--
--   The law is Weil's: for a fixed point $P_0$ of $C$, the product of two effective divisors $D, D'$ of degree $g$ is the effective divisor $E$ with $E \sim D + D' - g P_0$, which for $(D, D')$ in a dense open is unique (as $\ell(D + D' - gP_0) = 1$) and again supported on $C_0$; a companion rational map for division is constructed the same way, and these rational maps satisfy the group axioms on dense opens. The formal statement asserts only the existence of a strict birational group law on $D(u_0)$, not this description of $m$. For $g = 0$ the statement is trivial ($S_0 = K$ and $X$ is a point).
--
--   Role: this is the input of Weil's group chunk theorem (theorem 204dcb51, `AlgebraicGeometry.exists_grpObj_of_strictBirationalGroupLaw`, whose hypotheses are exactly conditions 1-3 for an integral separated $K$-scheme of finite type such as $X$). Together they give Weil's construction of the Jacobian of $C$: a smooth connected group variety $J$ over $K$ containing $D(u_0) \subseteq C^{(g)}$ as a dense open subscheme on which the group law of $J$ is $m$.
--
--   **Formalization Note**: the hypotheses are Mathlib's `FunctionField K F` ($F$ finite over `RatFunc K`), with `Algebra.IsSeparable (RatFunc K) F` and the scalar towers $K \subseteq K[X] \subseteq K(X) \subseteq F$; `DecidableEq (RatFunc K)` is a technical instance used by the definition of the genus. $B$ is `FunctionField.ringOfIntegers K F`. The genus $g$ is `RamanujanPetersson.RR.genusFK K F` (public Definitions RPLib_F2): Riemann's genus $g = 1 + \max_D (\deg D - \ell(D))$, the maximum over divisors $D$ on the places of $F/K$ (the height-one primes of $B$ and of the integral closure of the valuation ring of $K(x)$ at infinity), with $\ell(D) = \dim_K L(D)$; it equals $\dim_K \mathbb A_F / (\mathbb A_F(0) + F)$. $S_g$ is `RamanujanPetersson.JacSym.SymRing K B g` (public Definitions RPLib_F2), the fixed-point subalgebra `FixedPoints.subalgebra` of `PiTensorProduct K (fun _ : Fin g => B)` under `Equiv.Perm (Fin g)` acting by $\sigma(b_1 \otimes \cdots \otimes b_g) = b_{\sigma^{-1}(1)} \otimes \cdots \otimes b_{\sigma^{-1}(g)}$. $X$ is `Spec (Localization.Away u0)` with structure morphism `sX = Spec.map (algebraMap K _)`, $X \times_K X$ is `pullback sX sX`, $\Omega$ is `Ω : (pullback sX sX).Opens` and $m$ is a morphism from the open subscheme `Ω.toScheme`. The morphisms $\Phi$ and $\Psi$ are given by their two projections ($\Phi$: the inclusion followed by the first projection, and $m$; $\Psi$: $m$, and the inclusion followed by the second projection), which determines them. A closed point is a point `a` with `IsClosed {a}`; the closed points of $\Omega$ are the `z : Ω` with `IsClosed {z.1}` in $X \times_K X$. In the associativity clause $z_1 = (a, b)$, $z_2 = (b, c)$, $z_3 = (ab, c)$ and $z_4 = (a, bc)$. Conditions 1-3 are written exactly as the hypotheses of 204dcb51 with `k := K`.
-- source:
--   A. Weil, Variétés abéliennes et courbes algébriques, Hermann, Paris 1948; J. S. Milne, Jacobian varieties, in: Arithmetic Geometry (G. Cornell, J. H. Silverman, eds.), Springer 1986, §7 (Weil's construction of the Jacobian variety)

import Mathlib
import Definitions.hex_45.hex_d2.Def_RPLib_F2_043

set_option autoImplicit false

open Polynomial CategoryTheory Limits AlgebraicGeometry

theorem RamanujanPetersson.JacLaw.exists_strictBirationalGroupLaw_symRing_genus
    (K : Type) [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
    (F : Type) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
    [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
    [Algebra.IsSeparable (RatFunc K) F] :
    ∃ u0 : RamanujanPetersson.JacSym.SymRing K (FunctionField.ringOfIntegers K F)
        (RamanujanPetersson.RR.genusFK K F), u0 ≠ 0 ∧
      let X : Scheme.{0} := Spec (.of (Localization.Away u0))
      let sX : X ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away u0)))
      ∃ (Ω : (pullback sX sX).Opens) (m : Ω.toScheme ⟶ X) (Φ Ψ : Ω.toScheme ⟶ pullback sX sX),
        Φ ≫ pullback.fst sX sX = Ω.ι ≫ pullback.fst sX sX ∧ Φ ≫ pullback.snd sX sX = m ∧
        IsOpenImmersion Φ ∧
        Ψ ≫ pullback.fst sX sX = m ∧ Ψ ≫ pullback.snd sX sX = Ω.ι ≫ pullback.snd sX sX ∧
        IsOpenImmersion Ψ ∧
        (∀ a : X, IsClosed ({a} : Set X) →
          ∃ z ∈ Ω, IsClosed ({z} : Set (pullback sX sX : Scheme.{0})) ∧ pullback.fst sX sX z = a) ∧
        (∀ b : X, IsClosed ({b} : Set X) →
          ∃ z ∈ Ω, IsClosed ({z} : Set (pullback sX sX : Scheme.{0})) ∧ pullback.snd sX sX z = b) ∧
        (∀ z₁ z₂ z₃ z₄ : Ω, IsClosed {z₁.1} → IsClosed {z₂.1} → IsClosed {z₃.1} → IsClosed {z₄.1} →
          pullback.snd sX sX z₁.1 = pullback.fst sX sX z₂.1 →
          pullback.fst sX sX z₃.1 = m z₁ → pullback.snd sX sX z₃.1 = pullback.snd sX sX z₂.1 →
          pullback.fst sX sX z₄.1 = pullback.fst sX sX z₁.1 → pullback.snd sX sX z₄.1 = m z₂ →
          m z₃ = m z₄) := by
  sorry
