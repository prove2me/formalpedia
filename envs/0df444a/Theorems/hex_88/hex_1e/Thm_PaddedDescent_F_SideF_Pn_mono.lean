-- Prove2me | Theorems.hex_88.hex_1e.Thm_PaddedDescent_F_SideF_Pn_mono
-- name    : PaddedDescent.F.SideF.Pn_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:29:18.126633+00:00
-- url     : https://prove2.me/theorems/881e26b0-9f9b-4543-8e3b-bc3d5e035958
-- title:
--   Side F: Pn mono
-- statement:
--   `Pn g` is monotone in the label length.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/SideF.lean#L64-L64
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/SideF.lean#L64-L64

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_60.hex_bf.Def_PaddedDescent_F_RebalG
import Definitions.hex_1e.hex_e9.Def_PaddedDescent_F_Price
import Definitions.hex_86.hex_dc.Def_StepMachines_Prog_SidePresents
import Definitions.hex_c1.hex_21.Def_NetworkStatements
import Mathlib.Algebra.Polynomial.Coeff
import Definitions.hex_da.hex_75.Def_PaddedDescent_F_SideF
set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.SideF
open Groundwork Groundwork.Prog Groundwork.Grid Finset

theorem PaddedDescent.F.SideF.Pn_mono {g a b : ℕ} (h : a ≤ b) : Pn g a ≤ Pn g b := by sorry
