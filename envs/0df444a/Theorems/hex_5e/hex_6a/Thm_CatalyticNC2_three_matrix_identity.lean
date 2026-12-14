-- Prove2me | Theorems.hex_5e.hex_6a.Thm_CatalyticNC2_three_matrix_identity
-- name    : CatalyticNC2.three_matrix_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:04:17.369641+00:00
-- url     : https://prove2.me/theorems/5e6a636b-e3a1-555b-836e-ecbc50e09cf1
-- title:
--   Three-matrix cancellation: $A(Y)+A(Y+M)=M_0M_1M_2$ over $\mathbb{F}_2$
-- statement:
--   This is the three-matrix case of the cancellation behind the Pivot Identity.
--
--   Let $M_0,M_1,M_2$ and $Y_0,Y_1,Y_2$ be $W\times W$ matrices over $\mathbb{F}_2$, for any $W\ge 0$. For a triple $Z=(Z_0,Z_1,Z_2)$ write
--
--   $$A(Z)=M_0Z_1Z_2+Z_0M_1Z_2+Z_0Z_1M_2.$$
--
--   Then
--
--   $$A(Y)+A(Y+M)=M_0M_1M_2,$$
--
--   where $Y+M=(Y_0+M_0,\,Y_1+M_1,\,Y_2+M_2)$.
--
--   The identity shows that two evaluations of $A$, one on arbitrary masks and one on the masks shifted by the true matrices, recover the product whatever the masks are. It is the model for the general identity on $2k+1$ matrices.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 5, Section 3, paragraph "Warm-up: three matrices"

import Mathlib

namespace CatalyticNC2

theorem three_matrix_identity {W : ℕ}
    (M₀ M₁ M₂ Y₀ Y₁ Y₂ : Matrix (Fin W) (Fin W) (ZMod 2)) :
    (M₀ * Y₁ * Y₂ + Y₀ * M₁ * Y₂ + Y₀ * Y₁ * M₂) +
      (M₀ * (Y₁ + M₁) * (Y₂ + M₂) + (Y₀ + M₀) * M₁ * (Y₂ + M₂) +
        (Y₀ + M₀) * (Y₁ + M₁) * M₂) =
      M₀ * M₁ * M₂ := by sorry

end CatalyticNC2
