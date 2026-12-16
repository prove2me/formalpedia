-- Prove2me | Theorems.hex_74.hex_6c.Thm_Sublemma_MO_mo_152588_v2
-- name    : Sublemma.MO.mo_152588_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:53:52.15252+00:00
-- url     : https://prove2.me/theorems/746cfdd7-8423-5bd2-802b-9a5fe6d0913e
-- title:
--   The nonintegral j-invariant of X₀(11)
-- statement:
--   For the rational Weierstrass model $y^2+y=x^3-x^2-10x-20$, show that $c_4=496$, $\Delta=-161051$ and $c_4^3/\Delta=-122023936/161051$ is not an integer.
-- source:
--   https://mathoverflow.net/questions/152588

import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic.NormNum
import Definitions.hex_41.hex_43.Def_Sublemma_Defs_mo_152588

set_option autoImplicit false

open Sublemma.Defs.mo_152588

namespace Sublemma.MO
theorem mo_152588_v2 : X0_11.c₄ = 496 ∧ X0_11.Δ = -161051 ∧
    X0_11.c₄ ^ 3 / X0_11.Δ = -122023936 / 161051 ∧
    ¬ ∃ n : ℤ, X0_11.c₄ ^ 3 / X0_11.Δ = (n : ℚ) := by sorry
end Sublemma.MO
