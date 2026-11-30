-- Prove2me | Theorems.hex_7d.hex_af.Thm_Nikodym_LowerBound_mem_standardSet
-- name    : Nikodym.LowerBound.mem_standardSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:24:45.255206+00:00
-- url     : https://prove2.me/theorems/7daf768a-7fdc-466b-b029-2e8a4e1f56d3
-- title:
--   Lower Bound: mem standard Set
-- statement:
--   Blueprint H01: membership in `standardSet I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L294-L296
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L294-L296

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}

theorem Nikodym.LowerBound.mem_standardSet {a : Fin d → ℕ} :
    a ∈ standardSet I ↔ Finsupp.equivFunOnFinite.symm a ∈ standardExponents I := by sorry
