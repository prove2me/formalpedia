-- Prove2me | Theorems.hex_4c.hex_04.Thm_Sublemma_MO_mo_216030_v2
-- name    : Sublemma.MO.mo_216030_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:53:52.638986+00:00
-- url     : https://prove2.me/theorems/4c0467c5-cfd4-55c3-90a5-c75f6f69b796
-- title:
--   Counting pairs of units with a small residue
-- statement:
--   Let $U=(\mathbb Z/\alpha\mathbb Z)^\times$ for $\alpha>0$ and let $S$ consist of units with least nonnegative representative below $N$. Each condition $(ab)^{-1}\in S$ and $a^{-1}b\in S$ holds for exactly $|U||S|$ ordered pairs $(a,b)\in U^2$.
-- source:
--   https://mathoverflow.net/questions/216030

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Definitions.hex_a8.hex_92.Def_Sublemma_Defs_mo_216030

set_option autoImplicit false

open Sublemma.Defs.mo_216030

namespace Sublemma.MO
theorem mo_216030_v2 : ∀ (α N : ℕ) [NeZero α],
    Fintype.card {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) //
       (ab.1 * ab.2)⁻¹ ∈ smallResidueUnits α N} =
        Fintype.card ((ZMod α)ˣ) * (smallResidueUnits α N).card
    ∧
    Fintype.card {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) //
       ab.1⁻¹ * ab.2 ∈ smallResidueUnits α N} =
        Fintype.card ((ZMod α)ˣ) * (smallResidueUnits α N).card := by sorry
end Sublemma.MO
