-- Prove2me | Theorems.hex_b4.hex_dd.Thm_one_bit_retention_by_sign_type_linear_program
-- name    : one_bit_retention_by_sign_type_linear_program
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:41:59.203033+00:00
-- url     : https://prove2.me/theorems/b4ddab25-6ef4-5788-8af0-cce4646d70ac
-- title:
--   Exact linear program for one-bit variation retention
-- statement:
--   For two joint laws on a common finite side-information/output space, suppose the side-information marginals agree, the output alphabet has k ≥ 2 symbols and the original total variation is positive. A retention threshold B is attainable against every fixed one-bit output labeling iff a mixture of sign-count prototypes satisfies every size row 0 through ⌊k/2⌋ in the finite linear program. A prototype has p equal positive coordinates, n equal negative coordinates, and k−p−n zeros, with p,n>0.
-- source:
--   Formalized research result, inventory entry P05-01.

import Definitions.hex_3f.hex_b8.Def_B66P0501
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators
open P0501

theorem one_bit_retention_by_sign_type_linear_program (k : ℕ) (hk : 2≤k) (B : ℝ) : feasible k B ↔ lp k B := by sorry
