-- Prove2me | Theorems.hex_85.hex_cb.Thm_SparsifyThenCount_eBD_polyT
-- name    : SparsifyThenCount.eBD_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T08:18:07.273312+00:00
-- url     : https://prove2.me/theorems/85cb68ff-afb9-442e-a2b8-b62e9f1df1f5
-- title:
--   Sparsify Then Count: e BD poly T
-- statement:
--   The exponent function of the merged function is polynomial-time, if the solver, `pick` and `slU`
--   are.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/SparsifyThenCount/CertBoth.lean#L49-L51
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/SparsifyThenCount/CertBoth.lean#L49-L51

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6e.hex_31.Def_SparsifyThenCount_Defs
import Definitions.hex_ed.hex_34.Def_SparsifyThenCount_CertTop
import Definitions.hex_7a.hex_4b.Def_UniformInK_Cert_Both
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_17.hex_83.Def_ClauseBound_Alg_CertTop
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Definitions.hex_59.hex_29.Def_SparsifyThenCount_CertBoth
set_option autoImplicit false
section
section
open SparsifyThenCount
open Groundwork Groundwork.Prog PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.ParityChecks UniformInK UniformInK.CertBoth VariableBound

theorem SparsifyThenCount.eBD_polyT {Idx : Type} [Enc Idx] (S : Solver Idx) (hS : S.Poly) {pick : U → U × Idx} {slU : U → U} (hpick : PolyT pick) (hsl : PolyT slU) :
    PolyT (eBD S pick slU) := by sorry
