-- Prove2me | Theorems.hex_c4.hex_5a.Thm_ExactEmbezzlement_proposition_2_3
-- name    : ExactEmbezzlement.proposition_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:51.430205+00:00
-- url     : https://prove2.me/theorems/c45aad25-f399-543a-8ec9-b0d5be3597f7
-- title:
--   Proposition 2.3 — equality case of Cauchy–Schwarz for contractions
-- statement:
--   Let $X,Y\in B(H)$ be contractions and $\zeta,\xi\in H$ unit vectors. If $\langle X\zeta,Y\xi\rangle=1$ then
--   $$X\zeta=Y\xi .$$
--   This is the tool that turns the scalar conditions of exact embezzlement into vector identities.
--
--   Differences from the source: none.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Proposition 2.3, p. 6 (PDF page 6)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Proposition 2.3 (arXiv:2605.22713v2, p. 6): for contractions `X, Y` and unit vectors
`ζ, ξ`, `⟨Xζ, Yξ⟩ = 1` (paper's inner product, `= ⟪Yξ, Xζ⟫`) forces `Xζ = Yξ`. -/
theorem proposition_2_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (X Y : H →L[ℂ] H) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (ζ ξ : H) (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1) (h : ⟪Y ξ, X ζ⟫_ℂ = 1) : X ζ = Y ξ := by sorry

end ExactEmbezzlement
