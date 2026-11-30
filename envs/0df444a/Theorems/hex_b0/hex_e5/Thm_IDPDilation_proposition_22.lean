-- Prove2me | Theorems.hex_b0.hex_e5.Thm_IDPDilation_proposition_22
-- name    : IDPDilation.proposition_22
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:33:17.389136+00:00
-- url     : https://prove2.me/theorems/b0e5fc21-3dd7-50bb-9e18-00f85a220920
-- title:
--   Proposition 22 of [Lig26]: any period for Lemma 8 or Theorem 1 satisfies $M\ge2^{\Delta^m-1}$
-- statement:
--   Let $m,\Delta\ge1$ with $\Delta^m\ge8$, and let $M$ be a positive integer. Then:
--
--   1. if every polyhedron $M\cdot\{x\in\mathbb R^n_{\ge0}: Ax=b\}$ with $A\in\{-\Delta,\dots,\Delta\}^{m\times n}$ (any $n$) and $b\in\mathbb Z^m$ has the integer decomposition property (the conclusion of Lemma 8), then
--   $$M\ge2^{\Delta^m-1};$$
--   2. if for every $A\in\{-\Delta,\dots,\Delta\}^{m\times n}$, every separable convex $f:\mathbb R^n\to\mathbb R\cup\{\infty\}$ and every $r\in\mathbb Z^m$ the value function $h(z)=\inf\{f(x): Ax=r+Mz,\ x\in\mathbb Z^n\}$ is convex extensible on $\mathbb Z^m$ (the conclusion of Theorem 1), then again $M\ge2^{\Delta^m-1}$.
--
--   This is the explicit form of the lower bound $M\ge2^{\Omega(\Delta^m)}$ of Proposition 22 of [Lig26]: in both cases $\mathrm{lcm}\{1,\dots,\Delta^m-1\}$ divides $M$, and Nair's inequality $\mathrm{lcm}\{1,\dots,U\}\ge2^U$ for $U\ge7$ converts divisibility into the exponential bound. It shows that the dilation factor of Lemma 8 and the period of Theorem 1 are tight up to the constant in the exponent's base.
--
--   **Formalization Note** The class in item 1 is the set of sized integer matrices with $m$ rows and entries bounded by $\Delta$, as in `IDPDilation.lemma_8`; item 2 uses `FourBlockIP.FPT.valueFn` and `ConvexExtensibleOnExt` as in `IDPDilation.theorem_1_convex_extensible`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, p. 30, Proposition 22: 'Any positive integer M satisfying the conditions of Lemma 8 or Theorem 1 must be at least M ≥ 2^{Ω(∆m)}.' Proof: '... lcm{1, 2, ..., U} = 2^{Ω(U)} = 2^{Ω(∆m)} [40] divides any M that satisfies the conditions of Lemma 8. As a result of Proposition 7, this lower bound also applies to Theorem 1.' Here U = ∆^m − 1 and [40] is Nair's bound lcm{1,...,U} ≥ 2^U (U ≥ 7).

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem proposition_22 (m Δ M : ℕ) (hm : 1 ≤ m) (hΔ : 1 ≤ Δ) (hU : 8 ≤ Δ ^ m) (hM : 0 < M) :
    (IDPAfterDilation {S : SizedMatrix | S.1 = m ∧ ∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)} M →
      2 ^ (Δ ^ m - 1) ≤ M) ∧
    ((∀ {n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      ∀ (f : SepConvexExt n) (r : Fin m → ℤ),
        ConvexExtensibleOnExt (valueFn A f r M) Set.univ) →
      2 ^ (Δ ^ m - 1) ≤ M) := by sorry

end IDPDilation
