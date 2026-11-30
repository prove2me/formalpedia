-- Prove2me | Theorems.hex_56.hex_cc.Thm_FairSelling_GeneralTPS_exists_TPS_SEFX_of_step
-- name    : FairSelling.GeneralTPS.exists_TPS_SEFX_of_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:42:13.944433+00:00
-- url     : https://prove2.me/theorems/56cc3bb1-cd5e-433e-b51b-3cfa2a79a5b8
-- title:
--   General TPS: exists TPS SEFX of step
-- statement:
--   **Theorem 2 (SEFX half) reduces to the improvement step.**  If for every `ε > 0` the
--   improvement step of Algorithm 6 can always be performed, then every allocation instance admits a
--   valid outcome that gives every agent at least `n/(2n−1)` of its truncated proportional share and
--   is SEFX.
--
--   Source: https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxGeneral.lean#L395-L410
-- source:
--   https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxGeneral.lean#L395-L410

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_16.hex_c1.Def_RequestProject_LemmaEleven
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_4b.hex_5c.Def_RequestProject_TPSSefx
import Definitions.hex_f6.hex_f1.Def_RequestProject_TPSSefxGeneral
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.GeneralTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}

theorem FairSelling.GeneralTPS.exists_TPS_SEFX_of_step (v : Fin n → G → ℝ) (p : G → ℝ) (hn : 0 < n)
    (hp : ∀ g, 0 ≤ p g)
    (hstep : ∀ eps : ℝ, 0 < eps → ImprovementStep v p eps) :
    ∃ o : Outcome G n, o.Valid p ∧
      (∀ i, ((n : ℝ) / (2 * n - 1)) * TPS n (v i) p ≤ util (v i) o i) ∧ SEFX v p o := by sorry
