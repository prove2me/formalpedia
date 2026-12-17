-- Prove2me | Theorems.hex_7d.hex_80.Thm_Sublemma_MO_mo_254698
-- name    : Sublemma.MO.mo_254698
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:36:26.299544+00:00
-- url     : https://prove2.me/theorems/7d8062a1-7a6a-5698-9fe4-d0b03bbd8d12
-- title:
--   MO 254698: the maps g1, g2 act on the surface x*y - z^2 + 1 = 0 in Z^3
-- statement:
--   # MO 254698: the maps g1, g2 act on the surface x*y - z^2 + 1 = 0 in Z^3
--
--   Source: https://mathoverflow.net/questions/254698
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
--
--   The question asks for all orbits of the group generated freely by g1(x,y,z) = (y,x,-z) and
--   g2(x,y,z) = (y,x+y+2z,-y-z) on V = {(x,y,z) in Z^3 | x*y - z^2 + 1 = 0}. This file formalizes
--   only the premise that makes the question meaningful, not the orbit classification: both
--   generators map V into V, and g1 is an involution. (The orbit classification itself is not claimed.)
-- source:
--   https://mathoverflow.net/questions/254698

import Mathlib
import Definitions.hex_4a.hex_17.Def_Sublemma_Rem_mo_254698

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_254698 : (∀ p ∈ V, g1 p ∈ V ∧ g2 p ∈ V) ∧ (∀ p : ℤ × ℤ × ℤ, g1 (g1 p) = p) := by sorry
end Sublemma.MO
