-- Prove2me | Theorems.hex_8f.hex_25.Thm_Printed_eStar_le
-- name    : Printed.eStar_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:01:08.794938+00:00
-- url     : https://prove2.me/theorems/8f250007-32d0-4931-9ff9-4794e01f030a
-- title:
--   Printed: e Star le
-- statement:
--   If (K, e) is achievable for infinitely many K, then e* ≤ e.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Printed/Achievable.lean#L124-L124
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Printed/Achievable.lean#L124-L124

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d0.hex_06.Def_Printed_Close
import Definitions.hex_82.hex_2f.Def_Printed_Coding
import Definitions.hex_48.hex_c4.Def_Printed_Absorb
import Definitions.hex_1a.hex_bb.Def_QueryMachines_Poly
import Definitions.hex_2b.hex_51.Def_ToTuring_Poly_Brute
import Mathlib.Tactic
import Definitions.hex_a4.hex_67.Def_Printed_Achievable
import Theorems.hex_1d.hex_01.Thm_Paper_eStar_le

set_option autoImplicit false
section
section
open Printed
open Finset Groundwork Groundwork.Prog Eight.SecNetworks QueryMachines

theorem Printed.eStar_le {e : ℝ} (h : ∀ K₀ : ℕ, ∃ K, K₀ ≤ K ∧ Achievable K e) : eStar ≤ e := by sorry
