-- Prove2me | Theorems.hex_54.hex_4f.Thm_ClauseBound_Gen_Rate_K_succ
-- name    : ClauseBound.Gen.Rate.K_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T00:16:26.812346+00:00
-- url     : https://prove2.me/theorems/544f4f5e-2379-4d91-8d65-865e5425a6b1
-- title:
--   Rate: K succ
-- statement:
--   K_{ℓ+1} = g_ℓ².
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Gen/Rate.lean#L63-L63
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Gen/Rate.lean#L63-L63

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7d.hex_97.Def_ClauseBound_Gen_RateAux
import Definitions.hex_84.hex_7c.Def_ClauseBound_Gen_PartA
import Definitions.hex_58.hex_0c.Def_ClauseBound_Gen_Rate
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Gen ClauseBound.Gen.Rate
open Groundwork PaddedDescent.F ClauseBound.Alg Levels.Gen
variable {P : PiecesF} {ρ : ℝ} {c x₀ : ℕ}

theorem ClauseBound.Gen.Rate.K_succ (x₀ l : ℕ) : K x₀ (l + 1) = g x₀ l ^ 2 := by sorry
