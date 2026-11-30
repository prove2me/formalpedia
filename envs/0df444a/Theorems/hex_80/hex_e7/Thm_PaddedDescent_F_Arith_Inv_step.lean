-- Prove2me | Theorems.hex_80.hex_e7.Thm_PaddedDescent_F_Arith_Inv_step
-- name    : PaddedDescent.F.Arith.Inv.step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T23:44:36.287309+00:00
-- url     : https://prove2.me/theorems/80e71752-f44a-4801-9136-2d76e3e02280
-- title:
--   Inv: step
-- statement:
--   One level preserves the invariant.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/ArithInv.lean#L101-L131
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/ArithInv.lean#L101-L131

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2d.hex_db.Def_PaddedDescent_Seq
import Definitions.hex_18.hex_62.Def_PaddedDescent_F_ArithLevel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_b4.hex_a7.Def_PaddedDescent_F_ArithInv
set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Arith
open Groundwork.Prog (nRect)
variable {t X Z Qm Wm L j lam B cnt : ℕ}

theorem PaddedDescent.F.Arith.Inv.step (hZ : 25 * Kseq t ^ 2 ≤ 2 * Z) (hZQ : Z ≤ Qm) (hL : Qm + 1 ≤ 2 ^ L) (hj : j + 1 ≤ t)
    (h : Inv t X Z Qm Wm L (j + 1) lam B cnt) :
    Inv t X Z Qm Wm L j (lamNext (Kseq j) (gseq j) lam) (bNext (Kseq j) (gseq j) lam B)
      (cnt * (lam + 1) ^ nRect (gseq j)) := by sorry
