-- Prove2me | Theorems.hex_4d.hex_6e.Thm_RamanujanPetersson_CoreA_tateModule_Pic0_free_rank_two_mul_genus
-- name    : RamanujanPetersson.CoreA.tateModule_Pic0_free_rank_two_mul_genus
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:44:44.139756+00:00
-- url     : https://prove2.me/theorems/4d6eb22d-98ab-513a-9096-ca23ae68b0d3
-- title:
--   The $\ell$-adic Tate module of $\mathrm{Pic}^0(\bar X)$ of a curve over $\mathbb F_q$ is free of rank $2g$ over $\mathbb Z_\ell$ ($\ell \nmid q$)
-- statement:
--   Let $\mathbb F_q$ be a finite field with $q$ elements and let $F/\mathbb F_q$ be a function field in one variable (a finite separable extension of $\mathbb F_q(x)$) whose full constant field (the algebraic closure of $\mathbb F_q$ in $F$) is $\mathbb F_q$; let $g$ be its genus. Let $\Omega$ be an algebraically closed field containing $F$. For $n \ge 1$ let $L_n \subseteq \Omega$ be the field with $q^n$ elements and $F_n = F L_n \subseteq \Omega$ the constant field extension of degree $n$, so that $\mathrm{Pic}(F_n)$ is the divisor class group of the curve $X_n = X \otimes \mathbb F_{q^n}$. Let $\mathrm{Pic}(\bar X) = \varinjlim_j \mathrm{Pic}(F_{(j+1)!})$ (direct limit along the conorm maps), with its degree map, $\mathrm{Pic}^0(\bar X)$ its degree-zero subgroup, the arithmetic Frobenius $\pi$ (induced by $c \mapsto c^q$ on the constants), and $h_n = \#\mathrm{Pic}^0(\bar X)^{\pi^n}$ (the class number of $F_n$). Let $\ell$ be a prime not dividing $q$, let $A = \mathrm{Pic}(\bar X)[\ell^\infty]$ be the $\ell$-primary torsion subgroup (it lies in $\mathrm{Pic}^0(\bar X)$) and let $\pi$ also denote the restriction of the Frobenius to $A$.
--
--   Then there are $k_0 \in \mathbb N$, elements $b_1, \dots, b_{2g}$ of $D = \ell^{k_0} A$ with $\ell b_i = 0$, and a matrix $M \in M_{2g}(\mathbb Z_\ell)$ such that $D$ is $\ell$-divisible and, writing $t_N\colon (\mathbb Z/\ell^N)^{2g} \to D$, $t_N(c) = \sum_i c_i\, b_{N,i}$ for the Tate coordinates at level $N$ (where $b_{1,i} = b_i$ and $b_{N+1,i}$ is a fixed choice of an element of $D$ with $\ell\, b_{N+1,i} = b_{N,i}$):
--   1. for every $N$, $t_N$ is injective and its image is $D[\ell^N]$; so $D[\ell^N] \cong (\mathbb Z/\ell^N)^{2g}$ and $T_\ell D \cong \mathbb Z_\ell^{2g}$;
--   2. $M$ is the matrix of $\pi$ in these coordinates: $\pi(t_N(c)) = t_N((M \bmod \ell^N)\, c)$ for all $N$ and $c$;
--   3. $A/D$ is finite; hence $T_\ell A = T_\ell D$ and the Tate module $T_\ell \mathrm{Pic}^0(\bar X) = T_\ell A$ is free of rank $2g$ over $\mathbb Z_\ell$;
--   4. there is $K_0$ such that for every $n \ge 1$: $\det(1 - M^n) \ne 0$ and $v_\ell(\det(1 - M^n)) \le v_\ell(h_n) \le v_\ell(\det(1 - M^n)) + K_0$;
--   5. $D = A$ if and only if $A$ is $\ell$-divisible;
--   6. $\#A[\ell] = \ell^{2g}$ if and only if $D = A$;
--   7. if $D = A$, then $v_\ell(\det(1 - M^n)) = v_\ell(h_n)$ for every $n \ge 1$.
--
--   In particular
--   $$
--   D[\ell^N] \cong (\mathbb Z/\ell^N\mathbb Z)^{2g} \ \text{ for all } N, \qquad \#(A/D) < \infty, \qquad T_\ell\, \mathrm{Pic}^0(\bar X) = \varprojlim_N \mathrm{Pic}^0(\bar X)[\ell^N] \cong \mathbb Z_\ell^{2g},
--   $$
--   with $\pi$ acting on $T_\ell$ through $M$.
--
--   This is the rank statement of the classical theorem $T_\ell \mathrm{Pic}^0(\bar X) \cong T_\ell J \cong \mathbb Z_\ell^{2g}$ for the Jacobian $J$ of $X$, stated here for the divisor class group of $\bar X$ itself, without a Jacobian. Together with the divisibility of $A$ (equivalently $\#\mathrm{Pic}^0(\bar X)[\ell] = \ell^{2g}$, item 6), item 7 relates the characteristic polynomial of Frobenius on $T_\ell$ to the class numbers $h_n$ of the constant field extensions, the link between the $L$-polynomial of $F$ and the action of Frobenius on $T_\ell$.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_F2_038`, file 038 of the flat Ramanujan-Petersson curve library (its import closure is `RPLib_F2_*`; all definitions and proofs there are sorry-free and use only the standard axioms). The hypotheses are Mathlib's `FunctionField Fq F` with `Algebra.IsSeparable (RatFunc Fq) F` and the scalar towers $\mathbb F_q \subseteq \mathbb F_q[X] \subseteq \mathbb F_q(X) \subseteq F$; `DecidableEq (RatFunc Fq)` is a technical instance; `hk : constField Fq F = ⊥` says that the full constant field `Places.constField Fq F = algebraicClosure Fq F` is $\mathbb F_q$; `Fact l.Prime` and `¬ l ∣ Fintype.card Fq` say that $\ell$ is a prime not dividing $q$. `genusF Fq F` is the genus $g$ of the library's Riemann-Roch data of $F$: $g = \dim_{\mathbb F_q} \mathbb A_F / (\mathbb A_F(0) + F)$ for the repartitions (adeles) $\mathbb A_F$ over the places of $F$ (the height-one primes of the integral closures of $\mathbb F_q[x]$ and of $\mathbb F_q[1/x]_{(1/x)}$ in $F$). `Aℓ Ω hk l` is `AddCommGroup.primaryComponent (PicBar Ω hk) l` (Mathlib's $\ell$-primary component), where `PicBar Ω hk` is the `AddCommGroup.DirectLimit` of `Pic (Lc Fq Ω ((j+1)!)) (Fc Fq F Ω ((j+1)!))` along conorm maps; `Lc Fq Ω n` is the fixed field in $\Omega$ of $x \mapsto x^{q^n}$, `Fc Fq F Ω n = IntermediateField.adjoin F (Lc Fq Ω n)`, and `Pic K E` is the group of divisors (finitely supported $\mathbb Z$-valued functions on the places of $E/K$) modulo principal divisors. `piA Ω hk l` is the arithmetic Frobenius `piBar Ω hk` (the direct limit of the Frobenius maps on the `Pic` of the constant field extensions) restricted to `Aℓ Ω hk l`; `hBar Ω hk n = Nat.card (fixedBar Ω hk n ⊓ PicBar0 Ω hk)` is the number of $\pi^n$-fixed classes of degree $0$ (`PicBar0` is the kernel of the degree). `smulHom A n` is $x \mapsto n \cdot x$, so `(smulHom (Aℓ Ω hk l) (l ^ k0)).range` is $D = \ell^{k_0} A$; the bound variable `hdiv` is the $\ell$-divisibility of $D$. `tateMap hdiv b1 hb1 N c = ∑ i, c i • tateBasis hdiv b1 N i`, where `tateBasis hdiv b1 1 = b1` and `tateBasis hdiv b1 (N+1) i` is `Classical.choose` of an $\ell$-th root (from `hdiv`) of `tateBasis hdiv b1 N i`. `IsTateMat hdiv b1 hb1 φ M` means `∀ N c, φ (tateMap hdiv b1 hb1 N c) = tateMap hdiv b1 hb1 N (M.map (PadicInt.toZModPow N) *ᵥ c)`, and `endD π n` is $\pi$ restricted to `(smulHom A n).range`. `ℤ_[l]` is Mathlib's `PadicInt` and `.valuation` its $\ell$-adic valuation; `padicValNat` is Mathlib's. The statement is not vacuous: the hypotheses hold e.g. for $F = \mathbb F_q(x)$ and $\Omega$ an algebraic closure of $F$, and for every curve of genus $g \ge 1$ items 1, 3 and 6 pin down $A[\ell^N]$ and $\#A[\ell]$ in terms of $g$.
-- source:
--   A. Weil, Courbes algébriques et variétés abéliennes, Hermann, Paris 1948; J. S. Milne, Abelian varieties, in: Arithmetic Geometry (G. Cornell, J. H. Silverman, eds.), Springer 1986, §15 (the Tate module); M. Rosen, Number Theory in Function Fields, Springer GTM 210, Ch. 5 and 11; lemma G1a (S4-CoreA) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_c4.hex_12.Def_RPLib_F2_038
set_option autoImplicit false

open scoped Polynomial
open RamanujanPetersson.Places RamanujanPetersson.RR RamanujanPetersson.CoreA

theorem RamanujanPetersson.CoreA.tateModule_Pic0_free_rank_two_mul_genus
    (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
    (F : Type) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
    [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
    [Algebra.IsSeparable (RatFunc Fq) F]
    (Ω : Type) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω] [IsAlgClosed Ω]
    (hk : constField Fq F = ⊥) (l : ℕ) [Fact l.Prime] (hq : ¬ l ∣ Fintype.card Fq) :
    ∃ (k0 : ℕ) (hdiv : ∀ y : (smulHom (Aℓ Ω hk l) (l ^ k0)).range, ∃ z, l • z = y)
      (b1 : Fin (2 * genusF Fq F) → (smulHom (Aℓ Ω hk l) (l ^ k0)).range) (hb1 : ∀ i, l • b1 i = 0)
      (M : Matrix (Fin (2 * genusF Fq F)) (Fin (2 * genusF Fq F)) ℤ_[l]),
      (∀ N, Function.Injective (tateMap hdiv b1 hb1 N) ∧
        ∀ x : (smulHom (Aℓ Ω hk l) (l ^ k0)).range, l ^ N • x = 0 → ∃ cb, tateMap hdiv b1 hb1 N cb = x) ∧
      IsTateMat hdiv b1 hb1 (endD (piA Ω hk l) (l ^ k0)) M ∧
      Finite (Aℓ Ω hk l ⧸ (smulHom (Aℓ Ω hk l) (l ^ k0)).range) ∧
      (∃ K0, ∀ n, 0 < n → (1 - M ^ n).det ≠ 0 ∧ (1 - M ^ n).det.valuation ≤ padicValNat l (hBar Ω hk n) ∧
        padicValNat l (hBar Ω hk n) ≤ (1 - M ^ n).det.valuation + K0) ∧
      ((smulHom (Aℓ Ω hk l) (l ^ k0)).range = ⊤ ↔ ∀ y : Aℓ Ω hk l, ∃ z, l • z = y) ∧
      (Nat.card {x : Aℓ Ω hk l // l • x = 0} = l ^ (2 * genusF Fq F) ↔
        (smulHom (Aℓ Ω hk l) (l ^ k0)).range = ⊤) ∧
      ((smulHom (Aℓ Ω hk l) (l ^ k0)).range = ⊤ →
        ∀ n, 0 < n → (1 - M ^ n).det.valuation = padicValNat l (hBar Ω hk n)) := by
  sorry
