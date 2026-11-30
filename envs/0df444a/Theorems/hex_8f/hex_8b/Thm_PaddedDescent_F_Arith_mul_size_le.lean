-- Prove2me | Theorems.hex_8f.hex_8b.Thm_PaddedDescent_F_Arith_mul_size_le
-- name    : PaddedDescent.F.Arith.mul_size_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:32:33.625015+00:00
-- url     : https://prove2.me/theorems/8f8bea07-f0cd-4d71-89de-0d2baf86cc3e
-- title:
--   Arith: mul size le
-- statement:
--   e·size n ≤ n/2^(sOf n) for every e ≤ Y = Ytop (sOf n), when sOf n ≥ 1.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/ArithStack.lean#L51-L55
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/ArithStack.lean#L51-L55

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_42.hex_96.Def_PaddedDescent_F_LenList
import Definitions.hex_9d.hex_cb.Def_PaddedDescent_Threshold
import Definitions.hex_9f.hex_43.Def_SparsifyWidthK_Interfaces
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_b1.hex_81.Def_PaddedDescent_F_ArithStack
import Theorems.hex_c2.hex_05.Thm_Groundwork_SatNet_mul_size_le

set_option autoImplicit false
section
section
set_option exponentiation.threshold 1024
open PaddedDescent PaddedDescent.F PaddedDescent.F.Arith
open Groundwork Groundwork.Sparsify PaddedDescent.F.Lists
open WidthK (theta bsum)
open WidthK.Prog (stepK)

theorem PaddedDescent.F.Arith.mul_size_le {n e : ℕ} (hs : 1 ≤ sOf n) (he : e ≤ Ytop (sOf n)) : e * Nat.size n ≤ n / 2 ^ sOf n := by sorry
