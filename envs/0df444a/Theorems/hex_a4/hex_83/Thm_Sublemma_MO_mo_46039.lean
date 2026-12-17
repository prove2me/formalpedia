-- Prove2me | Theorems.hex_a4.hex_83.Thm_Sublemma_MO_mo_46039
-- name    : Sublemma.MO.mo_46039
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:03.563621+00:00
-- url     : https://prove2.me/theorems/a4838426-5b15-5ca5-8536-5e482c915ca4
-- title:
--   MO 46039: the curve y^2 = x^3 - x over F_5, its j-invariant and the endomorphism i
-- statement:
--   # MO 46039: the curve y^2 = x^3 - x over F_5, its j-invariant and the endomorphism i
--
--   Source: https://mathoverflow.net/questions/46039
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
--
--   The question considers E: y^2 = x^3 - x over F_5, states that j(E) = -2 and that
--   i : (x,y) -> (-x, 2y) is an endomorphism with i^2 = -1 (so End contains Z[i]). This file formalizes
--   only these stated facts, not the polarization count asked for: (1) j = 1728 * 4a^3/(4a^3+27b^2)
--   with (a,b) = (-1,0) equals -2 in F_5; (2) i maps affine points of E to affine points of E, and i
--   applied twice is the negation (x,y) -> (x,-y); (3) E has exactly 7 affine points over F_5.
-- source:
--   https://mathoverflow.net/questions/46039

import Mathlib
import Definitions.hex_54.hex_37.Def_Sublemma_Rem_mo_46039

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_46039 :
    (1728 * (4 * (-1 : ZMod 5) ^ 3) * (4 * (-1 : ZMod 5) ^ 3 + 27 * 0 ^ 2)⁻¹ = -2) ∧
    (∀ p : ZMod 5 × ZMod 5, onE p → onE (iMap p) ∧ iMap (iMap p) = (p.1, -p.2)) ∧
    ((Finset.univ.filter (fun p : ZMod 5 × ZMod 5 => p.2 ^ 2 = p.1 ^ 3 - p.1)).card = 7) := by sorry
end Sublemma.MO
