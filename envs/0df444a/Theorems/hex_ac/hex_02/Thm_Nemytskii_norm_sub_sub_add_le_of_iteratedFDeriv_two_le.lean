-- Prove2me | Theorems.hex_ac.hex_02.Thm_Nemytskii_norm_sub_sub_add_le_of_iteratedFDeriv_two_le
-- name    : Nemytskii.norm_sub_sub_add_le_of_iteratedFDeriv_two_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-17T22:05:30.394606+00:00
-- url     : https://prove2.me/theorems/ac020308-9055-5cab-b34c-167d62df85b4
-- title:
--   Mixed second differences on a product bounded by D²
-- statement:
--   Let $P, E, F$ be real normed spaces, $S \subseteq P$ and $B \subseteq E$ open and convex, and $\Phi : P \times E \to F$ of class $C^2$ on $S \times B$ with $\|D^2\Phi\| \le M$ there. Then for $p, p' \in S$ and $b, b' \in B$,
--   $$\|\Phi(p',b') - \Phi(p',b) - \Phi(p,b') + \Phi(p,b)\| \le M\,\|p'-p\|\,\|b'-b\| .$$
--
--   **Role.** Controls mixed differences of a function of two variables by its second derivative; used for remainder estimates that must vanish when one variable is zero.
--
--   **Formalization Note.** $P \times E$ carries the sup norm; $D^2\Phi$ is `iteratedFDeriv ℝ 2 Φ`.
-- source:
--   Standard calculus in normed spaces (mean value inequality, Taylor's formula)

import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **Mixed second differences on a product.** Let `S ⊆ P` and `B ⊆ E` be open convex subsets of
real normed spaces and `Φ` a `C²` map on `S × B` with `‖D² Φ‖ ≤ M`. Then for `p, p' ∈ S` and
`b, b' ∈ B`, `‖Φ(p', b') - Φ(p', b) - Φ(p, b') + Φ(p, b)‖ ≤ M ‖p' - p‖ ‖b' - b‖`. -/
theorem norm_sub_sub_add_le_of_iteratedFDeriv_two_le {P E F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set P} {B : Set E} (hS : IsOpen S) (hSc : Convex ℝ S) (hB : IsOpen B)
    (hBc : Convex ℝ B) {Φ : P × E → F} (hΦ : ContDiffOn ℝ 2 Φ (S ×ˢ B)) {M : ℝ}
    (hM : ∀ w ∈ S ×ˢ B, ‖iteratedFDeriv ℝ 2 Φ w‖ ≤ M) {p p' : P} (hp : p ∈ S) (hp' : p' ∈ S)
    {b b' : E} (hb : b ∈ B) (hb' : b' ∈ B) :
    ‖Φ (p', b') - Φ (p', b) - Φ (p, b') + Φ (p, b)‖ ≤ M * ‖p' - p‖ * ‖b' - b‖ := by
  sorry

end Nemytskii
