-- Prove2me | Theorems.hex_97.hex_9d.Thm_ThmCount_sq_eq
-- name    : ThmCount.sq_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:10:38.357515+00:00
-- url     : https://prove2.me/theorems/979dcdfd-505f-4aaa-8216-1f5275c0a0bc
-- title:
--   Thm Count: sq eq
-- statement:
--   ε^{-2}·log₂(1/ε)² is the square of log₂(1/ε)/ε.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/ThmCount/MEps.lean#L81-L83
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/ThmCount/MEps.lean#L81-L83

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_06.hex_ca.Def_ThmCount_Defs
import Definitions.hex_e7.hex_99.Def_ThmCount_Rates
import Definitions.hex_ed.hex_81.Def_SparsificationLemma_Cal_Alpha
import Definitions.hex_a0.hex_d7.Def_SparsificationLemma_Cal_Beta
import Definitions.hex_31.hex_e1.Def_SparsificationLemma_Cal_Thr
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_61.hex_fa.Def_SparsificationLemma_StepSparsify
import Definitions.hex_8a.hex_cf.Def_SparsificationLemma_Sketch
import Mathlib.Tactic
import Definitions.hex_6f.hex_c1.Def_ThmCount_MEps
set_option autoImplicit false
section
section
open ThmCount
open PaperSentences

theorem ThmCount.sq_eq {e : ℝ} (e0 : 0 < e) (lam : ℝ) : e ^ (-2 : ℝ) * lam ^ 2 = (lam / e) ^ 2 := by sorry
