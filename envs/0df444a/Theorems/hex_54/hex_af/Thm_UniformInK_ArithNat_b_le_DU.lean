-- Prove2me | Theorems.hex_54.hex_af.Thm_UniformInK_ArithNat_b_le_DU
-- name    : UniformInK.ArithNat.b_le_DU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:49:31.490188+00:00
-- url     : https://prove2.me/theorems/54affe4d-d17e-411a-907e-9a87b1797978
-- title:
--   Arith Nat: b le DU
-- statement:
--   β + 3 ≤ 2^β for β = `betaU k s` and k ≥ 1.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/UniformInK/Top/ArithNat.lean#L67-L74
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/UniformInK/Top/ArithNat.lean#L67-L74

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_cb.hex_1d.Def_UniformInK_Top_ArithDefs
import Definitions.hex_b2.hex_a8.Def_ClauseBound_ParityChecks_Sizes
import Definitions.hex_30.hex_3b.Def_ClauseBound_ParityChecks_ArithAux
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_85.hex_b4.Def_ClauseBound_Alg_TopArith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_03.hex_0b.Def_UniformInK_Top_ArithNat
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open UniformInK UniformInK.ArithNat
open Groundwork PaddedDescent PaddedDescent.F CountKSatRate ClauseBound.Alg ClauseBound.Alg.TopArith ClauseBound.TopN ClauseBound.TopN.Arith ClauseBound.ParityChecks
variable {β k K n C₀ : ℕ}

theorem UniformInK.ArithNat.b_le_DU {k : ℕ} (s : ℕ) (hk : 1 ≤ k) : betaU k s + 3 ≤ 2 ^ betaU k s := by sorry
