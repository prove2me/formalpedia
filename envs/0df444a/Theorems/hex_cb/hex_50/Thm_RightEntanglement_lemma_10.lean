-- Prove2me | Theorems.hex_cb.hex_50.Thm_RightEntanglement_lemma_10
-- name    : RightEntanglement.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:07.7596+00:00
-- url     : https://prove2.me/theorems/cb50061f-be6e-59ae-9037-750fe49d3c21
-- title:
--   Lemma 10 — binary matching: $E^aF^b=0$ for $ab=-s$ forces projections with $E^a=F^{sa}$
-- statement:
--   Let $E^+,E^-,F^+,F^-\succeq0$ be operators on a complex Hilbert space with $E^++E^-=F^++F^-=I$. Fix $s\in\{+1,-1\}$. If $E^aF^b=0$ whenever $ab=-s$, then all four effects are (orthogonal) projections and $E^a=F^{sa}$ for $a\in\{+1,-1\}$.
--
--   Differences from the source:
--   - encoding: signs a, b, s ∈ {+1, −1} → elements of ℤˣ (whose elements are exactly ±1); projections as `IsStarProjection`; reason: same instances
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Lemma 10, p. 17

import Definitions.hex_8c.hex_a3.Def_RightEntanglement_HilbertOps

namespace RightEntanglement

/-- Lemma 10 (binary matching), arXiv:2610.06512v1, p. 17. Let `E^+, E^-, F^+, F^- ⪰ 0` be
operators on a complex Hilbert space with `E^+ + E^- = F^+ + F^- = I`, signs indexed by
`ℤˣ = {+1, −1}`, and fix `s ∈ {+1, −1}`. If `E^a F^b = 0` whenever `ab = −s`, then all four
effects are projections and `E^a = F^{sa}` for `a ∈ {+1, −1}`. -/
theorem lemma_10 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E F : ℤˣ → H →L[ℂ] H) (hEpos : ∀ a, (E a).IsPositive) (hFpos : ∀ b, (F b).IsPositive)
    (hE : E 1 + E (-1) = 1) (hF : F 1 + F (-1) = 1) (s : ℤˣ)
    (h : ∀ a b : ℤˣ, a * b = -s → E a * F b = 0) :
    (∀ a, IsStarProjection (E a)) ∧ (∀ b, IsStarProjection (F b)) ∧ ∀ a, E a = F (s * a) := by sorry

end RightEntanglement
