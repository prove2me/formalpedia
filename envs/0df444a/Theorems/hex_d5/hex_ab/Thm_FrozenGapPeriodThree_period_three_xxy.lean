-- Prove2me | Theorems.hex_d5.hex_ab.Thm_FrozenGapPeriodThree_period_three_xxy
-- name    : FrozenGapPeriodThree.period_three_xxy
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:49:36.595719+00:00
-- url     : https://prove2.me/theorems/d5ab9d82-1b6d-5f99-be6b-978626fef67b
-- title:
--   Period-three obstruction for two affine blocks in the pattern XXY
-- statement:
--   Let $A,D$ be coprime integers and $b_1\ne b_2$ integers with $|b_2-b_1|<D^2+DA+A^2$. Then $D^3-A^3$ does not divide $A^2b_1+ADb_1+D^2b_2$. Proof: the numerator equals $\Phi_3b_1+D^2(b_2-b_1)$ with $\Phi_3=D^2+DA+A^2$, which divides $D^3-A^3$; so $\Phi_3\mid D^2(b_2-b_1)$; since $\Phi_3=A^2+D(D+A)$ is coprime to $D$, $\Phi_3\mid b_2-b_1$, and the size bound forces $b_1=b_2$. This is the period-three obstruction for a macro word $XXY$ of two affine blocks with common slope $A$, denominator $D$ and intercepts $b_1,b_2$: its composite $(A^3x+A^2b_1+ADb_1+D^2b_2)/D^3$ has no integer fixed point.
-- source:
--   Collatz frozen-gap project (private), period-three XXY obstruction.

import Mathlib

namespace FrozenGapPeriodThree
theorem period_three_xxy (A D b₁ b₂ : ℤ) (hcop : IsCoprime A D) (hne : b₁ ≠ b₂)
    (hsize : |b₂ - b₁| < D ^ 2 + D * A + A ^ 2) :
    ¬ (D ^ 3 - A ^ 3) ∣ A ^ 2 * b₁ + A * D * b₁ + D ^ 2 * b₂ := by sorry
end FrozenGapPeriodThree
