-- Prove2me | Theorems.hex_d2.hex_d7.Thm_PaddedDescent_F_CertTop_two_pow_sOf_le
-- name    : PaddedDescent.F.CertTop.two_pow_sOf_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:30:54.968016+00:00
-- url     : https://prove2.me/theorems/d2d783be-8b3b-4a7b-939f-de4bae04ab1e
-- title:
--   Cert Top: two pow s Of le
-- statement:
--   2^(sOf n) is at most n + 1.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/CertTop.lean#L72-L81
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/CertTop.lean#L72-L81

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_97.hex_92.Def_PaddedDescent_F_CertSparsify
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_14.hex_63.Def_PaddedDescent_F_CertTop
set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.CertTop
open Groundwork Groundwork.Prog Groundwork.Prog.Count Groundwork.Sparsify
open WidthK (theta)
open WidthK.Prog (stepK)
variable {α : Type} [Enc α]

theorem PaddedDescent.F.CertTop.two_pow_sOf_le (n : ℕ) : 2 ^ sOf n ≤ n + 1 := by sorry
