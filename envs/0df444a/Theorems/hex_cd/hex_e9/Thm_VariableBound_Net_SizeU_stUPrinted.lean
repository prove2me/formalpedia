-- Prove2me | Theorems.hex_cd.hex_e9.Thm_VariableBound_Net_SizeU_stUPrinted
-- name    : VariableBound.Net.SizeU.stUPrinted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:47:25.955783+00:00
-- url     : https://prove2.me/theorems/cde92fcb-6be0-41f7-bfa4-0e874e1a431e
-- title:
--   Size U: st UPrinted
-- statement:
--   Step 3, «The total», display (68) as printed: in the setting of Step 3 for m > n̄, with g ≥ 1
--   nodes and M ≤ 14n from display (61), the network of an admissible profile has
--   U ≤ 6k(n + log(2Δ)) + 28kn·log(96Δ·log(2Δ)) + 2g². Follows from display (68) with M.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/SizeU.lean#L262-L275
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/SizeU.lean#L262-L275

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_84.hex_64.Def_VariableBound_Net_Defs
import Definitions.hex_6b.hex_9f.Def_VariableBound_Net_Tests
import Definitions.hex_30.hex_2f.Def_VariableBound_Params_Ineq
import Definitions.hex_e9.hex_31.Def_ClauseBound_ParityChecks_Binom
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_0c.hex_5c.Def_VariableBound_Net_SizeU
set_option autoImplicit false
section
section
open VariableBound VariableBound.Net VariableBound.Net.SizeU
open Finset Groundwork AppVariables
variable {k g n nb M : ℕ} {D : Dat} {fl : Bool} {y : ℕ}

theorem VariableBound.Net.SizeU.stUPrinted (h : StU) : StUPrinted := by sorry
