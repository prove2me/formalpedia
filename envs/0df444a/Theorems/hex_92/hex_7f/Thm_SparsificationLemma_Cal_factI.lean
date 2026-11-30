-- Prove2me | Theorems.hex_92.hex_7f.Thm_SparsificationLemma_Cal_factI
-- name    : SparsificationLemma.Cal.factI
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:08:21.48797+00:00
-- url     : https://prove2.me/theorems/927f4e34-c342-48e2-8d5d-e56937901645
-- title:
--   Cal: fact I
-- statement:
--   Fact (i), with β₁ + … + β_{k−1}: no path of the tree has more than (β₁ + … + β_{k−1})·n steps.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Cal/Facts.lean#L48-L48
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Cal/Facts.lean#L48-L48

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bb.hex_b5.Def_SparsificationLemma_Cal_Defs
import Definitions.hex_a0.hex_d7.Def_SparsificationLemma_Cal_Beta
import Definitions.hex_31.hex_e1.Def_SparsificationLemma_Cal_Thr
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Definitions.hex_9c.hex_7f.Def_SparsificationLemma_Shrink
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_37.hex_82.Def_SparsificationLemma_Cal_Facts
set_option autoImplicit false
section
section
open SparsificationLemma SparsificationLemma.Cal
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate UniformInK

theorem SparsificationLemma.Cal.factI : FactI := by sorry
