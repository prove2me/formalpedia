-- Prove2me | Theorems.hex_9d.hex_4f.Thm_SparseRatInterp_lemma_2_16
-- name    : SparseRatInterp.lemma_2_16
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:07:13.25678+00:00
-- url     : https://prove2.me/theorems/9d4f92c7-dd2a-5d6e-be46-26a553383f07
-- title:
--   Lemma 2.16 — for $f\in\mathcal P_{\mathrm{Factors}}(n,s,d)$: $f(G_{(m)})\ne0$ and $\deg_u f(G_{(m,i)})=\deg_{x_i}f$
-- statement:
--   Let $f\in\mathcal P_{\mathrm{Factors}}(n,s,d)$ and $m=(nds)^2$, with $q$ a prime in $[m,2m]$ and distinct nodes. Then:
--
--   1. $f(G_{(m)})\ne0$.
--   2. For every $1\le i\le n$, $\deg_u\bigl(f(G_{(m,i)})\bigr)=\deg_{x_i}(f)$.
--   3. In particular, if $x_i\notin\mathrm{var}(f)$ then $f(G_{(m,i)})$ does not depend on $u$, while if $x_i\in\mathrm{var}(f)$ then $\deg_u(f(G_{(m,i)}))\ge1$.
--
--   **Formalization Note** $f(G_{(m,i)})$ is an element of $F[t,y,z,w][u]$ (`Polynomial (MvPolynomial (Fin 4) F)`), $\deg_u$ is `natDegree`, and "does not depend on $u$" says that it is a constant polynomial in $u$. The algorithmic sentence of item 1 (recovering $f\in\mathcal P(n,s,d)$ from $f(G_{(m)})$) is the separate statement `lemma_2_16_recover`.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Lemma 2.16, p. 10 ([CS26b, Lemma 3.4, Corollaries 3.5, 3.6])

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem lemma_2_16 {F : Type} [Field F] (n s d q : ℕ)
    (hq : q.Prime) (hmq : ksM n s d ≤ q) (hq2 : q ≤ 2 * ksM n s d)
    (α : Fin (ksM n s d) → F) (β γ : Fin n → F)
    (hα : Function.Injective α) (hβ : Function.Injective β) (hγ : Function.Injective γ)
    (f : MvPolynomial (Fin n) F) (hf : InPF s d f) :
    bind₁ (gen n (ksM n s d) q α β γ) f ≠ 0 ∧
    (∀ i : Fin n,
      (MvPolynomial.aeval (revGen n (ksM n s d) q α β i) f).natDegree = f.degreeOf i) ∧
    (∀ i : Fin n,
      (i ∉ f.vars → ∃ c : MvPolynomial (Fin 4) F,
          MvPolynomial.aeval (revGen n (ksM n s d) q α β i) f = Polynomial.C c) ∧
      (i ∈ f.vars →
          1 ≤ (MvPolynomial.aeval (revGen n (ksM n s d) q α β i) f).natDegree)) := by sorry

end SparseRatInterp
