-- Prove2me | Theorems.hex_4b.hex_82.Thm_RamanujanPetersson_JacFrob_exists_isMonHom_frobenius_jacobian_degree_polyEnd_eq_natCard_ker
-- name    : RamanujanPetersson.JacFrob.exists_isMonHom_frobenius_jacobian_degree_polyEnd_eq_natCard_ker
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:43:14.479951+00:00
-- url     : https://prove2.me/theorems/4b82aacf-7826-5ca8-bc17-85445bfb7fae
-- title:
--   Frobenius endomorphism of the Jacobian of a curve over $\mathbb F_q$: $\deg G(\pi_J)$ equals $\#\ker G(\pi)$ on $\mathrm{Pic}^0(\bar X)$ when $p \nmid G(0)$
-- statement:
--   Let $\mathbb F_q$ be a finite field of characteristic $p$, let $F/\mathbb F_q$ be a function field in one variable, given as a finite separable extension of the rational function field $\mathbb F_q(x)$, whose full constant field is $\mathbb F_q$ ($\mathbb F_q$ is algebraically closed in $F$), and let $\Omega \supseteq F$ be an algebraically closed field. Let $\bar k \subseteq \Omega$ be the algebraic closure of $\mathbb F_q$ in $\Omega$, $\bar F = F\bar k \subseteq \Omega$ the compositum, $X$ the smooth projective curve over $\mathbb F_q$ with function field $F$ and $\bar X = X_{\bar k}$, the curve over $\bar k$ with function field $\bar F$. Let $J$ be Weil's Jacobian of $\bar F/\bar k$, a commutative group variety over $\bar k$, with the canonical isomorphism $J(\bar k) \cong \mathrm{Pic}^0(\bar X)$ (a $\bar k$-point $a$ goes to the class of $\sigma_a(D) - D$). Let $\pi$ be the arithmetic Frobenius acting on $\mathrm{Pic}^0(\bar X) = \varinjlim_n \mathrm{Pic}^0(X_{\mathbb F_{q^n}})$: on each constant field extension $F\mathbb F_{q^n}$ it is the automorphism over $F$ raising the constants to the $q$-th power, acting on divisor classes through its action on places.
--
--   **Theorem.** There is a homomorphism of group schemes $\pi_J \colon J \to J$ over $\bar k$ which acts on $J(\bar k) \cong \mathrm{Pic}^0(\bar X)$ as $\pi$, and for every integer polynomial $G = \sum_n g_n T^n \in \mathbb Z[T]$ with $p \nmid G(0)$ the endomorphism $G(\pi_J) = \sum_n g_n \pi_J^n$ of $J$ (sums for the group law of $J$) satisfies
--
--   $$\deg G(\pi_J) = \#\ker\bigl(G(\pi) \colon \mathrm{Pic}^0(\bar X) \to \mathrm{Pic}^0(\bar X)\bigr),$$
--
--   where $\deg f = [\bar k(J) : f^*\bar k(J)]$ for a dominant $f$ and $\deg f = 0$ otherwise, and $\#$ of an infinite set is $0$. Thus $G(\pi_J)$ is an isogeny exactly when $\ker G(\pi)$ is finite, and then it is separable of degree $\#\ker G(\pi)$. The reason is that $\pi_J$ has zero differential, so $d\,G(\pi_J) = G(0)$ is invertible on the tangent space at the origin when $p \nmid G(0)$. Taking $G = 1 - T^n$ gives $\deg(1 - \pi_J^n) = \#\mathrm{Pic}^0(\bar X)^{\pi^n}$, the step of Weil's proof of the Riemann hypothesis for curves that turns degrees of isogenies into class numbers and point counts. The formal statement asserts the existence of $\pi_J$ with these properties; $\pi_J$ is unique, since a morphism of varieties over $\bar k$ is determined by its action on $\bar k$-points.
--
--   **Formalization Note**: the hypotheses are Mathlib's `FunctionField Fq F` with `Algebra.IsSeparable (RatFunc Fq) F` and the scalar towers $\mathbb F_q \subseteq \mathbb F_q[X] \subseteq \mathbb F_q(X) \subseteq F$; `DecidableEq (RatFunc Fq)` is a technical instance; the full constant field is `algebraicClosure Fq F = ⊥`. All other names are from the public Definitions RPLib_F2 (the import `Definitions.Def_RPLib_F2_064` and the files it imports). $\bar k$ is `JacFrob.kbar Fq Ω = algebraicClosure Fq Ω` and $\bar F$ is `JacFrob.Fbar Fq F Ω = IntermediateField.adjoin F (kbar Fq Ω)`, a function field over $\bar k$ through instances of the library. $J$ is `JacComplete.Jac (kbar Fq Ω) (Fbar Fq F Ω) : Over (Spec kbar)`, Weil's Jacobian: the commutative group object (`GrpObj`, `IsCommMonObj`) obtained from the birational group law on a dense open of the $g$-th symmetric power of the curve (theorem 82fea7a4) by the group chunk theorem (theorem 204dcb51); a $\bar k$-point is a morphism `𝟙_ (Over (Spec kbar)) ⟶ J`, and `JacComplete.jacPicEquiv : (𝟙_ _ ⟶ J) ≃* Multiplicative (Pic0K kbar Fbar)` is the isomorphism $J(\bar k) \cong \mathrm{Pic}^0$, where `Pic0K K F` is the group of degree-zero divisors on the places of $F/K$ modulo principal divisors. `IsMonHom π` (Mathlib) says that $\pi$ is a homomorphism of monoid objects. $\mathrm{Pic}^0(\bar X)$ with its Frobenius is `PicDescent.PicBar0 Ω hk` with `JacFrob.piBar0 Fq F Ω hk : Module.End ℤ (PicBar0 Ω hk)`: `PicBar` is the direct limit of the divisor class groups of the constant field extensions $F\mathbb F_{q^{(j+1)!}} \subseteq \Omega$ under conorm maps, `PicBar0` its degree-zero subgroup, and `piBar0` is induced by the automorphisms $c \mapsto c^q$ on constants. `JacFrob.Psi0Equiv Fq F Ω hk : PicBar0 Ω hk ≃+ Pic0K kbar Fbar` is the canonical identification (a class on $F\mathbb F_{q^n}$ goes to its conorm in $\bar F$); the second conjunct says that `a ≫ π` corresponds to `piBar0` applied to the class of `a`. `IsogDegB.polyEnd π G` is $\prod_n (\pi^{\circ n})^{g_n}$ in the commutative group `J ⟶ J` (pointwise group law), i.e. $G(\pi_J)$. `IsogDegA.degree f` for a morphism of irreducible schemes is `Module.finrank` of the function field of the source over the function field of the target (through $f^*$ at the generic point) if `f` is dominant, and $0$ otherwise; it is applied to the underlying morphism of schemes `.left`. The kernel is `LinearMap.ker (aeval (piBar0 Fq F Ω hk) G)` and `Nat.card` is $0$ on infinite types. $p$ is `ringChar Fq`.
-- source:
--   A. Weil, Courbes algébriques et variétés abéliennes, Hermann, Paris 1948 (Variétés abéliennes et courbes algébriques); J. S. Milne, Jacobian varieties, in: Arithmetic Geometry (G. Cornell, J. H. Silverman, eds.), Springer 1986, §7 and §19 (the Frobenius endomorphism and the zeta function)

import Mathlib
import Definitions.hex_0a.hex_46.Def_RPLib_F2_064

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

open Polynomial CategoryTheory Limits AlgebraicGeometry MonoidalCategory RamanujanPetersson

theorem RamanujanPetersson.JacFrob.exists_isMonHom_frobenius_jacobian_degree_polyEnd_eq_natCard_ker
    (Fq : Type*) [Field Fq] [Fintype Fq]
    (F : Type*) [Field F] [Algebra Fq F] [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F]
    [Algebra (RatFunc Fq) F] [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F]
    [FunctionField Fq F] [Algebra.IsSeparable (RatFunc Fq) F]
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
    (hk : algebraicClosure Fq F = ⊥) :
    ∃ π : JacComplete.Jac (JacFrob.kbar Fq Ω) (JacFrob.Fbar Fq F Ω) ⟶
        JacComplete.Jac (JacFrob.kbar Fq Ω) (JacFrob.Fbar Fq F Ω),
      IsMonHom π ∧
      (∀ a : 𝟙_ (Over (Spec (.of (JacFrob.kbar Fq Ω)))) ⟶
          JacComplete.Jac (JacFrob.kbar Fq Ω) (JacFrob.Fbar Fq F Ω),
        (JacFrob.Psi0Equiv Fq F Ω hk).symm
            (Multiplicative.toAdd (JacComplete.jacPicEquiv _ _ (a ≫ π))) =
          JacFrob.piBar0 Fq F Ω hk ((JacFrob.Psi0Equiv Fq F Ω hk).symm
            (Multiplicative.toAdd (JacComplete.jacPicEquiv _ _ a)))) ∧
      ∀ P : ℤ[X], ¬ ((ringChar Fq : ℕ) : ℤ) ∣ P.coeff 0 →
        IsogDegA.degree (IsogDegB.polyEnd π P).left =
          Nat.card (LinearMap.ker (aeval (JacFrob.piBar0 Fq F Ω hk) P)) := by
  sorry
