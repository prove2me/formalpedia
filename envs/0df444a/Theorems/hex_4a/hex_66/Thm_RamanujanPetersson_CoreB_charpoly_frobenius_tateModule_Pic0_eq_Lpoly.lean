-- Prove2me | Theorems.hex_4a.hex_66.Thm_RamanujanPetersson_CoreB_charpoly_frobenius_tateModule_Pic0_eq_Lpoly
-- name    : RamanujanPetersson.CoreB.charpoly_frobenius_tateModule_Pic0_eq_Lpoly
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:08:22.521826+00:00
-- url     : https://prove2.me/theorems/4a669f7f-345f-590f-b818-ca8388db8d40
-- title:
--   Frobenius on $T_\ell\,\mathrm{Pic}^0(\bar X)$ of a curve over $\mathbb F_q$ has characteristic polynomial $X^{2g}L(1/X)$, independent of $\ell$
-- statement:
--   Let $\mathbb F_q$ be a finite field with $q$ elements and let $F/\mathbb F_q$ be a function field in one variable (a finite separable extension of $\mathbb F_q(x)$) whose full constant field (the algebraic closure of $\mathbb F_q$ in $F$) is $\mathbb F_q$; let $X$ be the corresponding smooth projective curve, $g$ its genus, and $N_m = \#X(\mathbb F_{q^m}) = \sum_{\deg P \mid m} \deg P$ (sum over the places $P$ of $F$). Let $\Omega$ be an algebraically closed field containing $F$. For $n \ge 1$ let $L_n \subseteq \Omega$ be the field with $q^n$ elements and $F_n = F L_n \subseteq \Omega$ the constant field extension of degree $n$. Let $\mathrm{Pic}(\bar X) = \varinjlim_j \mathrm{Pic}(F_{(j+1)!})$ (direct limit along the conorm maps), $\mathrm{Pic}^0(\bar X)$ its degree-zero subgroup and $\pi$ the arithmetic Frobenius (induced by $c \mapsto c^q$ on the constants). For a prime $\ell \nmid q$ let $A = \mathrm{Pic}(\bar X)[\ell^\infty]$ be the $\ell$-primary torsion subgroup (it lies in $\mathrm{Pic}^0(\bar X)$), with $\pi$ restricted to $A$.
--
--   A *Tate frame* of $A$ consists of $k_0 \in \mathbb N$, a proof that $D = \ell^{k_0} A$ is $\ell$-divisible, elements $b_1, \dots, b_{2g} \in D$ with $\ell b_i = 0$, and the Tate coordinates $t_N\colon (\mathbb Z/\ell^N)^{2g} \to D$, $t_N(c) = \sum_i c_i\, b_{N,i}$, where $b_{1,i} = b_i$ and $b_{N+1,i}$ is a fixed choice of an element of $D$ with $\ell\, b_{N+1,i} = b_{N,i}$. A matrix $M \in M_{2g}(\mathbb Z_\ell)$ is a *Tate matrix* of $\pi$ for the frame if $\pi(t_N(c)) = t_N((M \bmod \ell^N)\, c)$ for all $N$ and $c$.
--
--   Then there are a monic polynomial $P \in \mathbb Z[X]$ and a multiset $\{\omega_1, \dots, \omega_{2g}\}$ of complex numbers with
--   $$
--   P(X) = \prod_{i=1}^{2g} (X - \omega_i), \qquad N_m = 1 + q^m - \sum_{i=1}^{2g} \omega_i^m \quad \text{for all } m \ge 1,
--   $$
--   so that $P(X) = X^{2g} L(1/X)$ for the $L$-polynomial $L(t) = \prod_i (1 - \omega_i t)$ of $F$ (the numerator of the zeta function $Z(t) = L(t)/((1-t)(1-qt))$), such that for every prime $\ell \nmid q$:
--   1. $A = \mathrm{Pic}(\bar X)[\ell^\infty]$ is $\ell$-divisible;
--   2. there is a Tate frame of $A$ whose maps $t_N$ are injective with image $D[\ell^N]$ for every $N$, together with a Tate matrix $M$ of $\pi$ for it;
--   3. for every Tate frame whose maps $t_N$ are all injective and every Tate matrix $M$ of $\pi$ for it,
--   $$
--   \det(X - M) = P(X) \ \text{ in } \mathbb Z_\ell[X] \qquad \text{and} \qquad N_m = 1 + q^m - \mathrm{Tr}(M^m) \ \text{ in } \mathbb Z_\ell \quad \text{for all } m \ge 1.
--   $$
--
--   So the characteristic polynomial of the Frobenius on the Tate module $T_\ell \mathrm{Pic}^0(\bar X) \cong \mathbb Z_\ell^{2g}$ has integer coefficients, does not depend on $\ell$, and is the reversed $L$-polynomial of $F$; this is the classical statement $\det(1 - \pi t \mid T_\ell J) = L(t)$ for the Jacobian $J$ of $X$, proved here for the divisor class group of $\bar X$ itself.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_F2_066`, file 066 of the flat Ramanujan-Petersson curve library (its import closure is `RPLib_F2_*`; all definitions and proofs there are sorry-free and use only the standard axioms). The hypotheses are Mathlib's `FunctionField Fq F` with `Algebra.IsSeparable (RatFunc Fq) F` and the scalar towers $\mathbb F_q \subseteq \mathbb F_q[X] \subseteq \mathbb F_q(X) \subseteq F$; `DecidableEq (RatFunc Fq)` is a technical instance; `hk : constField Fq F = ⊥` says that the full constant field `Places.constField Fq F = algebraicClosure Fq F` is $\mathbb F_q$; inside, `Fact l.Prime` and `¬ l ∣ Fintype.card Fq` say that $\ell$ is a prime not dividing $q$. `genusF Fq F` is the genus $g$ of the library's Riemann-Roch data of $F$: $g = \dim_{\mathbb F_q} \mathbb A_F / (\mathbb A_F(0) + F)$ for the repartitions (adeles) $\mathbb A_F$ over the places of $F$ (the height-one primes of the integral closures of $\mathbb F_q[x]$ and of $\mathbb F_q[1/x]_{(1/x)}$ in $F$). `numPoints Fq F m` is $N_m = \sum_{P,\ \deg P \mid m} \deg P$ over these places (for $m \ge 1$). `Aℓ Ω hk l` is `AddCommGroup.primaryComponent (PicBar Ω hk) l` (Mathlib's $\ell$-primary component), where `PicBar Ω hk` is the `AddCommGroup.DirectLimit` of `Pic (Lc Fq Ω ((j+1)!)) (Fc Fq F Ω ((j+1)!))` along conorm maps; `Lc Fq Ω n` is the fixed field in $\Omega$ of $x \mapsto x^{q^n}$, `Fc Fq F Ω n = IntermediateField.adjoin F (Lc Fq Ω n)`, and `Pic K E` is the group of divisors (finitely supported $\mathbb Z$-valued functions on the places of $E/K$) modulo principal divisors. `piA Ω hk l` is the arithmetic Frobenius `piBar Ω hk` (the direct limit of the Frobenius maps on the `Pic` of the constant field extensions) restricted to `Aℓ Ω hk l`. `smulHom A n` is $x \mapsto n \cdot x$, so `(smulHom (Aℓ Ω hk l) (l ^ k0)).range` is $D = \ell^{k_0} A$; the bound variable `hdiv` is the $\ell$-divisibility of $D$. `tateMap hdiv b1 hb1 N c = ∑ i, c i • tateBasis hdiv b1 N i`, where `tateBasis hdiv b1 1 = b1` and `tateBasis hdiv b1 (N+1) i` is `Classical.choose` of an $\ell$-th root (from `hdiv`) of `tateBasis hdiv b1 N i`. `IsTateMat hdiv b1 hb1 φ M` means `∀ N c, φ (tateMap hdiv b1 hb1 N c) = tateMap hdiv b1 hb1 N (M.map (PadicInt.toZModPow N) *ᵥ c)`, and `endD π n` is $\pi$ restricted to `(smulHom A n).range`. `ℤ_[l]` is Mathlib's `PadicInt`, `Matrix.charpoly` is $\det(X - M)$ and `Matrix.trace` the trace. The statement is not vacuous: the hypotheses hold e.g. for $F = \mathbb F_q(x)$ and $\Omega$ an algebraic closure of $F$, item 2 provides the Tate frames that item 3 is about, and $P$ and the $\omega_i$ are determined by the numbers $N_m$.
-- source:
--   A. Weil, Courbes algébriques et variétés abéliennes, Hermann, Paris 1948; J. S. Milne, Abelian varieties, in: Arithmetic Geometry (G. Cornell, J. H. Silverman, eds.), Springer 1986, §19 (the zeta function of a curve and the Frobenius on the Tate module); M. Rosen, Number Theory in Function Fields, Springer GTM 210, Ch. 5 and 11; lemma G1b (S4-CoreB) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_ac.hex_6d.Def_RPLib_F2_066
set_option autoImplicit false

open scoped Polynomial
open RamanujanPetersson.Places RamanujanPetersson.RR RamanujanPetersson.CoreA

theorem RamanujanPetersson.CoreB.charpoly_frobenius_tateModule_Pic0_eq_Lpoly
    (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
    (F : Type) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
    [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
    [Algebra.IsSeparable (RatFunc Fq) F]
    (Ω : Type) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω] [IsAlgClosed Ω]
    (hk : constField Fq F = ⊥) :
    ∃ (P : ℤ[X]) (ω : Multiset ℂ), P.Monic ∧ Multiset.card ω = 2 * genusF Fq F ∧
      P.map (Int.castRingHom ℂ) = (ω.map fun w => Polynomial.X - Polynomial.C w).prod ∧
      (∀ m : ℕ, 1 ≤ m →
        (numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (ω.map (· ^ m)).sum) ∧
      ∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ Fintype.card Fq →
        (∀ y : Aℓ Ω hk l, ∃ z, l • z = y) ∧
        (∃ (k0 : ℕ) (hdiv : ∀ y : (smulHom (Aℓ Ω hk l) (l ^ k0)).range, ∃ z, l • z = y)
          (b1 : Fin (2 * genusF Fq F) → (smulHom (Aℓ Ω hk l) (l ^ k0)).range) (hb1 : ∀ i, l • b1 i = 0)
          (M : Matrix (Fin (2 * genusF Fq F)) (Fin (2 * genusF Fq F)) ℤ_[l]),
          (∀ N, Function.Injective (tateMap hdiv b1 hb1 N) ∧
            ∀ x : (smulHom (Aℓ Ω hk l) (l ^ k0)).range, l ^ N • x = 0 → ∃ cb, tateMap hdiv b1 hb1 N cb = x) ∧
          IsTateMat hdiv b1 hb1 (endD (piA Ω hk l) (l ^ k0)) M) ∧
        ∀ (k0 : ℕ) (hdiv : ∀ y : (smulHom (Aℓ Ω hk l) (l ^ k0)).range, ∃ z, l • z = y)
          (b1 : Fin (2 * genusF Fq F) → (smulHom (Aℓ Ω hk l) (l ^ k0)).range) (hb1 : ∀ i, l • b1 i = 0)
          (M : Matrix (Fin (2 * genusF Fq F)) (Fin (2 * genusF Fq F)) ℤ_[l]),
          (∀ N, Function.Injective (tateMap hdiv b1 hb1 N)) →
          IsTateMat hdiv b1 hb1 (endD (piA Ω hk l) (l ^ k0)) M →
          M.charpoly = P.map (Int.castRingHom ℤ_[l]) ∧
          ∀ m : ℕ, 1 ≤ m →
            ((numPoints Fq F m : ℕ) : ℤ_[l]) = 1 + (Fintype.card Fq : ℤ_[l]) ^ m - Matrix.trace (M ^ m) := by
  sorry
