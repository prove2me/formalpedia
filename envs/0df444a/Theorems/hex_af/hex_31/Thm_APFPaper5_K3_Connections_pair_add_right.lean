-- Prove2me | Theorems.hex_af.hex_31.Thm_APFPaper5_K3_Connections_pair_add_right
-- name    : APFPaper5.K3.Connections.pair_add_right
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-17T06:10:15.572236+00:00
-- url     : https://prove2.me/theorems/af319c90-0e2f-4ad6-a11d-b64e06b43891
-- title:
--   pair add right
-- statement:
--   Result: pair add right. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   omit [DecidableEq ι] in
--   theorem pair_add_right (W : ι → ι → ℝ) (x y z : ι → ℝ) :
--       pair W x (fun a => y a + z a) = pair W x y + pair W x z
--   ```
--
--   Module context and limits: For a supplied finite real table, single basis reads fix its diagonal and symmetric pair reads determine the remaining entries. A quadratic bill on the unit circle is flat exactly when its cross price is zero; positive cross price fixes the minimizing table, not a unique signed vector. These are algebraic table and circle results, not constructed physical states, chances, or prices.
--
--   Source scope parameters:
--
--   ```lean
--   variable {ι : Type*} [Fintype ι] [DecidableEq ι]
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K3_free_number_on_each_connection:118; pullbacks v46; source SHA-256 9a7e70cb6a988b5fe9640fbbbd2eb2106425cc5f870aa5a31e48706f7f67de9d']

import Definitions.hex_26.hex_e0.Def_APFPaper5_K3_free_number_on_each_connection_Vocabulary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Algebra.Order.Ring.Cast
set_option autoImplicit false
universe apfNative_u_1

theorem APFPaper5.K3.Connections.pair_add_right :
∀ {ι : Type apfNative_u_1} [inst : Fintype.{apfNative_u_1} ι] (W : ι → ι → Real) (x y z : ι → Real),
  @Eq.{1} Real
    (@APFPaper5.K3.Connections.pair.{apfNative_u_1} ι inst W x fun (a : ι) =>
      @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (y a) (z a))
    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
      (@APFPaper5.K3.Connections.pair.{apfNative_u_1} ι inst W x y)
      (@APFPaper5.K3.Connections.pair.{apfNative_u_1} ι inst W x z)) := by sorry
