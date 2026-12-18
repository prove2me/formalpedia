-- Prove2me | Theorems.hex_af.hex_53.Thm_HlawkaSchatten_SchattenSharpness_hlawka_of_directed_dual_losses
-- name    : HlawkaSchatten.SchattenSharpness.hlawka_of_directed_dual_losses
-- status  : Proved
-- author  : @DavidDenisov
-- created : 2026-12-18T00:53:46.11749+00:00
-- url     : https://prove2.me/theorems/af5347c8-3db6-5d9d-8827-19c58dc9be99
-- title:
--   Improved two-point Hlawka criterion by retaining all six directed losses
-- statement:
--   Let $E$ be a real normed space, $1<L\le K$, $a^2\le K(K-L)$ and $b^2\le K(K-1)$. Put $c=2a+4b\ge0$. Assume that any two unit vectors $F,G$ in the continuous dual of $E$ satisfy
--   $$
--    \|LF-G\|+\|LG-F\|-2(L-1)\le c(2-\|F+G\|).
--   $$
--   Then for all $X_1,X_2,X_3\in E$,
--   $$
--    \sum_i\|X_i\|-\Big\|\sum_iX_i\Big\|\le
--    K\sum_{i<j}(\|X_i\|+\|X_j\|-\|X_i+X_j\|).
--   $$
--   In particular one may take $c=2\sqrt{K(K-L)}+4\sqrt{K(K-1)}$. The version with $a,b$ permits rational certificates. The larger allowable two-point coefficient improves the unrestricted matrix bound obtained by the earlier two-point criterion. The theorem is conditional on the binary estimate and does not establish the exact cyclic constant.
-- source:
--   Matrix Hlawka mission https://prove2.me/missions/49b70bc2-47db-4a02-9c0e-09cb693faab8 • Real symmetric reduction https://prove2.me/theorems/f23e26b6-a96a-4703-a78f-9238713ef33a. New formulation by Codex, drawing on Ezzeri Esa’s Schatten and cyclic definitions and the Prove2Me diagonal campaign.

import Mathlib.Analysis.Normed.Module.HahnBanach

theorem HlawkaSchatten.SchattenSharpness.hlawka_of_directed_dual_losses (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K L a b : ℝ) (hL : 1 < L) (hK : L ≤ K)
    (ha : a^2 ≤ K*(K-L)) (hb : b^2 ≤ K*(K-1)) (hc : 0 ≤ 2*a+4*b)
    (binary : ∀ F G : E →L[ℝ] ℝ, ‖F‖ = 1 → ‖G‖ = 1 →
       ‖L • F - G‖ + ‖L • G - F‖ - 2*(L-1) ≤
        (2*a+4*b)*(2-‖F+G‖)) (A B C : E) :
    ‖A‖+‖B‖+‖C‖-‖A+B+C‖ ≤
      K*((‖A‖+‖B‖-‖A+B‖)+(‖A‖+‖C‖-‖A+C‖)+(‖B‖+‖C‖-‖B+C‖)) := by sorry
