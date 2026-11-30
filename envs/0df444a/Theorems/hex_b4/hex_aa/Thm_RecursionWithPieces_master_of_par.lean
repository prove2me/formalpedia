-- Prove2me | Theorems.hex_b4.hex_aa.Thm_RecursionWithPieces_master_of_par
-- name    : RecursionWithPieces.master_of_par
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:37:42.11402+00:00
-- url     : https://prove2.me/theorems/b4aa8b42-8d5f-4728-8723-71c9131780b7
-- title:
--   Recursion With Pieces: master of par
-- statement:
--   Programs P with parameters (ρ, c), 1/2 ≤ ρ < 1, whose numbers of bits are at most 2λ (`P.m = 1`)
--   and which are polynomial-time (`P.Keeps`), and an x₀ ≥ 18 with 2^x₀ ≥ c + 5, give the conclusion R
--   for the solver made of P, the choice of the
--   level by the program `Pick.pick P x₀`, the precision s(ℓ) = ℓ + 1, and the rates in n and in m with
--   the exponent log₂(1/ρ) of the logarithms. The statement `StEndS R` is a hypothesis.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionWithPieces/Master.lean#L52-L82
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionWithPieces/Master.lean#L52-L82

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_52.hex_15.Def_RecursionWithPieces_Defs
import Definitions.hex_7c.hex_0d.Def_ClauseBound_Gen_Defs
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_b4.hex_b3.Def_GeneralPieces_Num_PartAUse
import Definitions.hex_72.hex_63.Def_GeneralPieces_Num_Asymptotic
import Definitions.hex_34.hex_8c.Def_UniformInK_Top_FallBack
import Definitions.hex_d2.hex_cd.Def_ClauseBound_MainBoth
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_e5.hex_9c.Def_ClauseBound_Gen_End
import Definitions.hex_9e.hex_39.Def_ClauseBound_Alg_Need
import Definitions.hex_0a.hex_cb.Def_RecursionWithPieces_Master
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open RecursionWithPieces
open Groundwork PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.End Levels.Gen ClauseBound.TopN ClauseBound.TopN.Arith ClauseBound.ParityChecks ClauseBound.Both UniformInK VariableBound GeneralPieces

theorem RecursionWithPieces.master_of_par {R : ∀ (Idx : Type) [Enc Idx], Solver Idx → (U → U × Idx) → (U → U) → (ℕ → ℝ) → (ℕ → ℝ) → Prop} (hEnd : StEndS R) {P : PiecesF} {ρ : ℝ} {c x₀ : ℕ} (hρ : 1 / 2 ≤ ρ) (hρ1 : ρ < 1)
    (hP : Par P ρ c) (hm : P.m = 1) (hKeeps : P.Keeps) (hx : 18 ≤ x₀) (hc : c + 5 ≤ 2 ^ x₀) :
    R _ (solverOf P) (Pick.pick P x₀) (fun u => () :: u) (SatK.rN 1 (Real.logb 2 (1 / ρ))) (SatM.rPow (Real.logb 2 (1 / ρ))) := by sorry
