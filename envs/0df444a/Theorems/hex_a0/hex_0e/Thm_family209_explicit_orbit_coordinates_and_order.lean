-- Prove2me | Theorems.hex_a0.hex_0e.Thm_family209_explicit_orbit_coordinates_and_order
-- name    : family209_explicit_orbit_coordinates_and_order
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T13:02:28.133638+00:00
-- url     : https://prove2.me/theorems/a00e4863-1e7d-5956-997d-a00f2a973a57
-- title:
--   The explicit Family 209 orbit and Weierstrass point of order 40
-- statement:
--   In a field of characteristic five, let a^4 = a^2 + a + 3 and b^2 = 2 − a. Then P = (a:1:b) is on the Fermat quartic and b is nonzero. The normalized images of (ra:r:b) for r = 1, 2, 3, 4 are (a, 2 − a), (a, a − 2), (a, a − 2), (a, 2 − a). On y² = x³ + 2x² + 4x + 3 the image from the branch point a^78 has order 40. The weighted sum with integer weights 1, 4, 9 and 16 is four times that point. If 391,680 annihilates the group, both the point and four times the point lie outside the image of multiplication by five. The companion exact audit checks the finite-field presentations and the count that supplies this annihilator. The paper's K-theoretic argument lies outside this theorem. Original witness computations by Alexander Richard Towell with Anthropic Claude assistance, with Lean proof by Towell and OpenAI Codex.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/476567a17bbaef31ff2e831ebf63fa242b279b40/rows/209/orbit/lean

import Mathlib

theorem family209_explicit_orbit_coordinates_and_order {F : Type} [Field F] [CharP F 5] [DecidableEq F]
    (a b : F) (ha : a ^ 4 = a ^ 2 + a + 3) (hb : b ^ 2 = 2 - a) :
    let W : WeierstrassCurve.Affine F := ⟨0, 2, 0, 4, 3⟩
    let sigma := a ^ 78
    let x := 4 * sigma ^ 3 / (a - sigma)
    let y := 4 * sigma ^ 3 * (2 - a) / (a - sigma) ^ 2
    let image (r : F) : F × F := (r * a / r, b ^ 2 / r ^ 2)
    (a ^ 4 + 1 = b ^ 4) ∧ b ≠ 0 ∧
    image 1 = (a, 2 - a) ∧ image 2 = (a, -(2 - a)) ∧
    image 3 = (a, -(2 - a)) ∧ image 4 = (a, 2 - a) ∧
    ∃ hq : W.Nonsingular x y,
      let Q : W.Point := WeierstrassCurve.Affine.Point.some _ _ hq
      addOrderOf Q = 40 ∧
      Q + (4 : ℕ) • (-Q) + (9 : ℕ) • (-Q) + (16 : ℕ) • Q = (4 : ℕ) • Q ∧
      ((∀ R : W.Point, (391680 : ℕ) • R = 0) →
        (¬ ∃ R : W.Point, (5 : ℕ) • R = Q) ∧
        (¬ ∃ R : W.Point, (5 : ℕ) • R = (4 : ℕ) • Q)) := by sorry
