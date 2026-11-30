-- Prove2me | Theorems.hex_8f.hex_b1.Thm_Eight_SecNetworks_Net_c_le
-- name    : Eight.SecNetworks.Net.c_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T21:20:58.424467+00:00
-- url     : https://prove2.me/theorems/8fb15691-7abb-4ca1-8e3f-520738baf8fb
-- title:
--   Net: c le
-- statement:
--   c_{a,b} ≤ P, by (i).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecNetworks_LemGrouping.lean#L174-L175
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecNetworks_LemGrouping.lean#L174-L175

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c9.hex_6b.Def_Eight_SecNetworks_Defs
import Definitions.hex_92.hex_bc.Def_SingleBitPieces_SecNetworks_LemGrouping
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Mathlib.Tactic
import Definitions.hex_d7.hex_11.Def_Eight_SecNetworks_LemGrouping
set_option autoImplicit false
section
section
open Eight Eight.SecNetworks
open Groundwork Groundwork.Prog Finset Stepped
open Eight.SecNetworks.Net
variable {g : ℕ} (N : Net g)
variable {N} {P B : ℕ}

theorem Eight.SecNetworks.Net.c_le (h : N.Is P B) {a b : Fin g} (hab : a ≠ b) : N.c a b ≤ P := by sorry
