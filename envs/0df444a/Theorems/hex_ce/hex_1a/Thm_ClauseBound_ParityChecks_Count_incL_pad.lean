-- Prove2me | Theorems.hex_ce.hex_1a.Thm_ClauseBound_ParityChecks_Count_incL_pad
-- name    : ClauseBound.ParityChecks.Count.incL_pad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:36:33.133042+00:00
-- url     : https://prove2.me/theorems/ce1a4ad7-a7aa-4fdf-ad62-c0b98962b30e
-- title:
--   Count: inc L pad
-- statement:
--   Empty checks at the end do not change the incidences.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/ParityChecks/Count.lean#L60-L62
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/ParityChecks/Count.lean#L60-L62

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_5f.hex_a9.Def_ClauseBound_ParityChecks_ProgDefs
import Definitions.hex_b0.hex_4a.Def_ClauseBound_ParityChecks_Run
import Definitions.hex_f4.hex_be.Def_ClauseBound_ParityChecks_RunF
import Definitions.hex_ee.hex_92.Def_PaddedDescent_F_Eval
import Definitions.hex_ee.hex_92.Def_PaddedDescent_F_Eval
import Definitions.hex_34.hex_0f.Def_ClauseBound_ParityChecks_Count
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.Count
open Finset Groundwork Groundwork.Prog PaddedDescent.F PaddedDescent.F.Mark PaddedDescent.F.Eval ClauseBound.Alg ClauseBound.TopN ClauseBound.TopN.EvalW _root_.ParityChecks

theorem ClauseBound.ParityChecks.Count.incL_pad (n : ℕ) (ψ : Fml) (Lam : List Chk) (t j : ℕ) : incL n ψ (Lam ++ List.replicate t []) j = incL n ψ Lam j := by sorry
