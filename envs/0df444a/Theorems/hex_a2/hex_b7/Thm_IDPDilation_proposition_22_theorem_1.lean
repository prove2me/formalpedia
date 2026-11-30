-- Prove2me | Theorems.hex_a2.hex_b7.Thm_IDPDilation_proposition_22_theorem_1
-- name    : IDPDilation.proposition_22_theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:27:29.746661+00:00
-- url     : https://prove2.me/theorems/a2b7af99-e33b-553e-9baf-8a46237778e7
-- title:
--   Proposition 22 of [Lig26] for Theorem 1: any valid period $M$ is divisible by $\mathrm{lcm}\{1,\dots,\Delta^m-1\}$
-- statement:
--   Let $m,\Delta\ge1$ and let $M$ be a positive integer with the property of Theorem 1 of [Lig26]: for every $n$, every $A\in\{-\Delta,\dots,\Delta\}^{m\times n}$, every separable convex $f:\mathbb R^n\to\mathbb R\cup\{\infty\}$ and every $r\in\mathbb Z^m$, the value function
--
--   $$h(z)=\inf\{f(x): Ax=r+Mz,\ x\in\mathbb Z^n\}$$
--
--   is convex extensible on $\mathbb Z^m$. Then
--
--   $$\mathrm{lcm}\{1,2,\dots,\Delta^m-1\}\ \text{ divides }\ M .$$
--
--   Since $\mathrm{lcm}\{1,\dots,U\}=2^{\Omega(U)}$, this gives the lower bound $M\ge2^{\Omega(\Delta^m)}$ of Proposition 22 for Theorem 1, showing that the period in Theorem 1 cannot be improved substantially.
--
--   **Formalization Note** Convex extensibility is `ConvexExtensibleOnExt` on all of $\mathbb Z^m$, exactly the conclusion of `IDPDilation.theorem_1_convex_extensible`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, p. 30, Proposition 22: 'Any positive integer M satisfying the conditions of Lemma 8 or Theorem 1 must be at least M ≥ 2^{Ω(∆m)}.' Proof: '... lcm{1, 2, ..., U} = 2^{Ω(U)} = 2^{Ω(∆m)} divides any M that satisfies the conditions of Lemma 8. As a result of Proposition 7, this lower bound also applies to Theorem 1.' Here U = ∆^m − 1.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem proposition_22_theorem_1 (m Δ M : ℕ) (hm : 1 ≤ m) (hΔ : 1 ≤ Δ) (hM : 0 < M)
    (h : ∀ {n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      ∀ (f : SepConvexExt n) (r : Fin m → ℤ),
        ConvexExtensibleOnExt (valueFn A f r M) Set.univ) :
    (Finset.Icc 1 (Δ ^ m - 1)).lcm id ∣ M := by sorry

end IDPDilation
