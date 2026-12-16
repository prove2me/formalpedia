-- Prove2me | Theorems.hex_4e.hex_ae.Thm_Sublemma_MO_mo_216030
-- name    : Sublemma.MO.mo_216030
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:12.13562+00:00
-- url     : https://prove2.me/theorems/4eaed991-6180-5a0b-ba70-89a80d7be4e6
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

set_option autoImplicit false

noncomputable def smallResidueUnits (α N : ℕ) [NeZero α] :
    Finset ((ZMod α)ˣ) := by
  classical
  exact Finset.univ.filter (fun u : (ZMod α)ˣ => u.val.val < N)

namespace Sublemma.MO
theorem mo_216030 : ∀ (α N : ℕ) [NeZero α],
    Fintype.card {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) //
       (ab.1 * ab.2)⁻¹ ∈ smallResidueUnits α N} =
        Fintype.card ((ZMod α)ˣ) * (smallResidueUnits α N).card
    ∧
    Fintype.card {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) //
       ab.1⁻¹ * ab.2 ∈ smallResidueUnits α N} =
        Fintype.card ((ZMod α)ˣ) * (smallResidueUnits α N).card := by sorry
end Sublemma.MO
