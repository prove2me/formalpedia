-- Prove2me | Theorems.hex_84.hex_b2.Thm_SparsificationLemma_stTreeG
-- name    : SparsificationLemma.stTreeG
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T00:56:53.893203+00:00
-- url     : https://prove2.me/theorems/84b255b8-4a3e-4d5f-b3ba-a442affe5fc1
-- title:
--   Sparsification Lemma: st Tree G
-- statement:
--   What the walk of the tree needs, for all thresholds with `ThrC` and k² ≤ τ, from `StExactlyOne`,
--   `StCountOfExactlyOne` and `StOutputsSame`: the identity of the counts is derived from «each
--   satisfying assignment of the input satisfies exactly one output».
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Gen.lean#L159-L178
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Gen.lean#L159-L178

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_bd.Def_SparsificationLemma_Defs
import Definitions.hex_a3.hex_72.Def_CountKSatRate_Tree
import Definitions.hex_8f.hex_91.Def_SparsificationLemma_Iface
import Definitions.hex_9c.hex_7f.Def_SparsificationLemma_Shrink
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Mathlib.Tactic.Ring
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open SparsificationLemma
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate UniformInK
open PaddedDescent.F.Mark (occ)

theorem SparsificationLemma.stTreeG (hEx : StExactlyOne) (hCnt : StCountOfExactlyOne) (hOld : StOutputsSame) : StTreeG := by sorry
