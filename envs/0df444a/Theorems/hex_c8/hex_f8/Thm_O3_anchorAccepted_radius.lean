-- Prove2me | Theorems.hex_c8.hex_f8.Thm_O3_anchorAccepted_radius
-- name    : O3.anchorAccepted_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:35.392568+00:00
-- url     : https://prove2.me/theorems/c8f827aa-4b2a-505f-a6db-8d247a39db86
-- title:
--   O3: anchor Accepted radius
-- statement:
--   The accepted anchor test and first-order convexity imply the exact radius
--   certificate `D ≤ 2R`.  No optimizer or radius is supplied to the algorithm;
--   they occur only in this correctness proof.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Anchor.lean#L53-L79
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Anchor.lean#L53-L79

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor
set_option autoImplicit true
open O3

theorem O3.anchorAccepted_radius {d : ℕ} {p : ℝ} (hp : 1 < p)
    {f : Point d → ℝ} {grad : Point d → Point d}
    (hconv : FirstOrderConvex f grad)
    {x₀ xstar y : Point d} {G D R : ℝ}
    (hmin : ∀ x, f xstar ≤ f x)
    (hG : G = lpNorm (conjugateExponent p) (grad x₀))
    (hGpos : 0 < G)
    (hR : lpNorm p (xstar - x₀) ≤ R)
    (haccept : AnchorTest f x₀ G D y) :
    D ≤ 2 * R := by sorry
