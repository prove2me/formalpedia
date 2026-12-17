-- Prove2me | Theorems.hex_52.hex_10.Thm_RightEntanglement_lemma_13
-- name    : RightEntanglement.lemma_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:03.645486+00:00
-- url     : https://prove2.me/theorems/52108407-973f-5eb6-9611-606672a5d1ff
-- title:
--   Lemma 13 — weighted binary matching: $E^aDF^b=0$ for $ab=-s$ forces projections commuting with $D$, $E^a=F^{sa}$
-- statement:
--   Let $D>0$ be a positive operator with trivial kernel on a complex Hilbert space, and let $E^+,E^-,F^+,F^-\succeq0$ satisfy $E^++E^-=F^++F^-=I$. Fix $s\in\{+1,-1\}$. If $E^aDF^b=0$ whenever $ab=-s$, then all four effects are (orthogonal) projections commuting with $D$, and $E^a=F^{sa}$ for $a\in\{+1,-1\}$.
--
--   Differences from the source:
--   - generalization: D > 0 (planned reading: positive definite, i.e. positive and invertible) → D positive with trivial kernel (strictly positive) on any complex Hilbert space; reason: the proof (p. 20) uses only cancellation of D on the left (D X = D Y ⇒ X = Y) and the square root of D; every positive invertible operator, and every positive definite matrix (Appendix B's use), is positive with trivial kernel
--   - encoding: signs and projections → signs in ℤˣ; projections as `IsStarProjection`; commuting as `Commute`; reason: same instances
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Lemma 13, p. 19

import Definitions.hex_8c.hex_a3.Def_RightEntanglement_HilbertOps

namespace RightEntanglement

/-- Lemma 13 (weighted binary matching), arXiv:2610.06512v1, p. 19. Let `D > 0` (a positive
operator with trivial kernel) on a complex Hilbert space, and let `E^+, E^-, F^+, F^- ⪰ 0` satisfy
`E^+ + E^- = F^+ + F^- = I`. Fix `s ∈ {+1, −1}`. If `E^a D F^b = 0` whenever `ab = −s`, then all four
effects are projections commuting with `D`, and `E^a = F^{sa}`. -/
theorem lemma_13 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →L[ℂ] H) (hD : D.IsPositive) (hDinj : Function.Injective D)
    (E F : ℤˣ → H →L[ℂ] H) (hEpos : ∀ a, (E a).IsPositive) (hFpos : ∀ b, (F b).IsPositive)
    (hE : E 1 + E (-1) = 1) (hF : F 1 + F (-1) = 1) (s : ℤˣ)
    (h : ∀ a b : ℤˣ, a * b = -s → E a * D * F b = 0) :
    (∀ a, IsStarProjection (E a) ∧ Commute (E a) D) ∧
      (∀ b, IsStarProjection (F b) ∧ Commute (F b) D) ∧ ∀ a, E a = F (s * a) := by sorry

end RightEntanglement
