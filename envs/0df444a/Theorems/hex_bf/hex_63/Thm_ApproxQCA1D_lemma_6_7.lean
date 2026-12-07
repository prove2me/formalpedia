-- Prove2me | Theorems.hex_bf.hex_63.Thm_ApproxQCA1D_lemma_6_7
-- name    : ApproxQCA1D.lemma_6_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:18.903854+00:00
-- url     : https://prove2.me/theorems/bf639958-4da7-5c7e-aa0a-234fae15bed2
-- title:
--   Lemma 6.7 — an $\varepsilon$-subalgebra is an $O(\varepsilon)$-C*-algebra close to an exact subalgebra (corrected: $I\in S$)
-- statement:
--   There is a universal constant $c$ such that the following holds. Let $H\neq0$ be a finite-dimensional Hilbert space and $(S,Q)$ an $\varepsilon$-subalgebra of $B(H)$ (Definition 6.6), $\varepsilon\ge0$, whose image contains the identity: $Q(I)=I$. Then
--   1. if $c\varepsilon<1$, the product $x\cdot y=Q(xy)$, with the adjoint as involution, gives $S$ the structure of a $c\varepsilon$-C\*-algebra (Definition 6.1);
--   2. there is an exact unital $*$-subalgebra $A\subseteq B(H)$ with
--   $$A=_{c\varepsilon}S,\quad\text{i.e. } A\subset_{c\varepsilon}S\ \text{and}\ S\subset_{c\varepsilon}A .$$
--
--   In Theorem 6.9 the lemma is applied to $Q=\mathrm{round}(P_AP_B)$, which satisfies $Q(I)=I$, to turn the approximately multiplicative image of $Q$ into an exact algebra.
--
--   Differences from the source:
--   - correction: (S, Q) any ε-subalgebra; (2) an exact subalgebra A (unital, Section 4 convention) with A =_{O(ε)} S → additional hypotheses H ≠ 0 (Nonempty ι) and Q(I) = I (the identity lies in S), for both parts; reason: as printed, (1) and (2) fail for the zero ε-subalgebra (Q = 0, S = {0}; also every S when H = 0): {0} has no unit e with |‖e‖ − 1| ≤ cε < 1, and I ∈_{cε} {0} fails; and (2) fails for S ∌ I: H = ℂ², p = diag(1,0), S = ℂp, Q(x) = x₁₁p is a 0-subalgebra (Q² = Q, Q(x*) = Q(x)*, ‖Q‖ ≤ 1, p² = p), but A =_0 S forces A = S ∌ I; the proof of (1) uses 'I is an exact unit for S', and Theorem 6.9's Q = round(P_A P_B) has Q(I) = I, so the excluded cases (I ∉ S) are never used. See DISPROOF.md
--   - reading: (1) 'an ε-C*-approximate algebra' → a cε-C*-algebra (Definition 6.1) for a universal c, whenever cε < 1; reason: the proof only gives O(ε) bounds, e.g. ‖xy − x·y‖ ≤ (2+ε)ε‖x‖‖y‖; Definition 6.1 requires the parameter below 1
--   - reading: the involution of S in (1) is not named → the adjoint of B(H) restricted to S; reason: the proof checks (x·y)* = y*·x* with the adjoint, using Q(x*) = Q(x)*
--   - reading: L(H) / B(H) for a Hilbert space H → Matrix ι ι ℂ = B(ℂ^ι), H finite-dimensional; reason: Section 4 (p. 6): 'all algebras are finite-dimensional'; every finite-dimensional Hilbert space is some ℂ^ι
--   - encoding: ε ≥ 0 (a tolerance) → hypothesis 0 ≤ ε; reason: excludes only negative ε, for which ‖Q‖ ≤ 1 + ε is unsatisfiable when S ≠ 0
-- source:
--   D. Ranard, M. Walter, F. Witteveen, Approximate QCAs in one dimension using approximate algebras, arXiv:2603.08702v1, p. 14, Lemma 6.7 (with Definition 6.6)

import Mathlib
import Definitions.hex_9c.hex_80.Def_ApproxQCA1D_OpAlg
import Definitions.hex_fd.hex_4c.Def_ApproxQCA1D_ApproxAlg

open scoped Matrix.Norms.L2Operator

namespace ApproxQCA1D

/-- Lemma 6.7 (arXiv:2603.08702v1, p. 14), with the unit of `B(H)` in `S` (corrected). There is a
universal constant `c` such that for every `ε`-subalgebra `(S, Q)` of `B(H) = Matrix ι ι ℂ`,
`H = ℂ^ι ≠ 0`, with `Q(I) = I`:
(1) if `c ε < 1`, the product `x · y = Q(xy)` (with the adjoint as involution) makes
    `S = image(Q)` a `c ε`-C*-algebra;
(2) some exact (unital ∗-)subalgebra `A ⊆ B(H)` satisfies `A =_{c ε} S`. -/
theorem lemma_6_7 : ∃ c : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ε : ℝ), 0 ≤ ε → IsEpsSubalgebra ε Q → Q 1 = 1 →
    (c * ε < 1 → ∃ 𝒜 : EpsCStarAlg (c * ε) (LinearMap.range Q),
        (∀ x y : LinearMap.range Q,
          ((𝒜.mul x y : LinearMap.range Q) : Matrix ι ι ℂ) = Q ((x : Matrix ι ι ℂ) * y)) ∧
        ∀ x : LinearMap.range Q,
          ((𝒜.inv x : LinearMap.range Q) : Matrix ι ι ℂ) = star (x : Matrix ι ι ℂ)) ∧
    ∃ A : StarSubalgebra ℂ (Matrix ι ι ℂ),
      NearIncl (A : Set (Matrix ι ι ℂ)) (LinearMap.range Q : Set (Matrix ι ι ℂ)) (c * ε) ∧
      NearIncl (LinearMap.range Q : Set (Matrix ι ι ℂ)) (A : Set (Matrix ι ι ℂ)) (c * ε) := by sorry

end ApproxQCA1D
