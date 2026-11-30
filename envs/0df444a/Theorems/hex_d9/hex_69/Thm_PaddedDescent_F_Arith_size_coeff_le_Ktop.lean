-- Prove2me | Theorems.hex_d9.hex_69.Thm_PaddedDescent_F_Arith_size_coeff_le_Ktop
-- name    : PaddedDescent.F.Arith.size_coeff_le_Ktop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:33:39.253689+00:00
-- url     : https://prove2.me/theorems/d969d9e7-0925-438b-9095-07a1532f284b
-- title:
--   Arith: size coeff le Ktop
-- statement:
--   16·(β + 2)·(Δ + 4)·2^s ≤ K_t, with β = `betaOf s`, for every Δ ≤ 2^β.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/ArithTopInv.lean#L139-L150
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/ArithTopInv.lean#L139-L150

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_0c.hex_df.Def_PaddedDescent_F_ArithGlob
import Definitions.hex_5e.hex_4b.Def_PaddedDescent_F_ArithTop
import Definitions.hex_4c.hex_45.Def_PaddedDescent_F_ArithWalk
import Definitions.hex_55.hex_fd.Def_PaddedDescent_F_ArithTopInv
set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Arith
open PaddedDescent PaddedDescent.F

theorem PaddedDescent.F.Arith.size_coeff_le_Ktop {Δ s : ℕ} (hΔ : Δ ≤ 2 ^ betaOf s) : 16 * (2 + betaOf s) * (Δ + 4) * 2 ^ s ≤ Ktop s := by sorry
