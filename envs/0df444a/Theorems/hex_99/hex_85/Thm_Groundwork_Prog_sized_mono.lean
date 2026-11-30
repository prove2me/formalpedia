-- Prove2me | Theorems.hex_99.hex_85.Thm_Groundwork_Prog_sized_mono
-- name    : Groundwork.Prog.sized_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:31:10.980508+00:00
-- url     : https://prove2.me/theorems/998516d8-b3f5-48a2-ae03-d164ff774022
-- title:
--   Prog: sized mono
-- statement:
--   The Prog construction uses the sized mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Count.lean#L96-L100
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Count.lean#L96-L100

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_0c.hex_ff.Def_StepMachines_Math_SatArith
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
set_option autoImplicit false
section
open Groundwork Groundwork.Prog
open Finset Groundwork.Prog.Count

theorem Groundwork.Prog.sized_mono {J σ τ : Type} [Fintype J] [LinearOrder J] {N : Network J σ τ} {P P' B : ℕ} (h : N.Sized P B)
    (hP : P ≤ P') : N.Sized P' B := by sorry
