-- Prove2me | Theorems.hex_9c.hex_e5.Thm_ThmCount_alpha_le
-- name    : ThmCount.alpha_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:14:20.696017+00:00
-- url     : https://prove2.me/theorems/9ce5e3ea-d828-49fc-ac8d-3637f8703377
-- title:
--   Thm Count: alpha le
-- statement:
--   At k = 3 and for 0 < ε ≤ 1/2: α ≤ 73·log₂(1/ε)/ε.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/ThmCount/MEps.lean#L36-L78
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/ThmCount/MEps.lean#L36-L78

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

theorem ThmCount.alpha_le {ε : ℚ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : (SparsificationLemma.Cal.alphaC 3 ε : ℝ) ≤ 73 * (Real.logb 2 (1 / (ε : ℝ)) / (ε : ℝ)) := by sorry
