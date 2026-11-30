-- Prove2me | Theorems.hex_81.hex_94.Thm_PairsToBound_theRecursionHasLevels
-- name    : PairsToBound.theRecursionHasLevels
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:00:31.114702+00:00
-- url     : https://prove2.me/theorems/8194a85a-f1de-47e2-b1b6-c6c86d5bccd6
-- title:
--   Pairs To Bound: the Recursion Has Levels
-- statement:
--   «That its pairs satisfy the hypothesis of Theorem D (a) is checked in the proof of Theorem A
--   (c)» (Step 6 of Appendix D), for every ρ and x₀ of Theorem A, with a constant that depends on c
--   alone.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/PairsToBound/Pairs.lean#L113-L120
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/PairsToBound/Pairs.lean#L113-L120

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6c.hex_4a.Def_PairsToBound_Defs
import Definitions.hex_a2.hex_d0.Def_GeneralPieces_Rec_Seq
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_f8.hex_32.Def_GeneralPieces_Rec_Chain
import Definitions.hex_24.hex_92.Def_GeneralPieces_Rec_Rate
import Definitions.hex_b9.hex_ca.Def_GeneralPieces_Rec_PartB
import Definitions.hex_1c.hex_9d.Def_GeneralPieces_Num_PartA
import Definitions.hex_b4.hex_b3.Def_GeneralPieces_Num_PartAUse
import Definitions.hex_72.hex_63.Def_GeneralPieces_Num_Asymptotic
import Definitions.hex_9e.hex_39.Def_ClauseBound_Alg_Need
import Definitions.hex_9f.hex_5c.Def_PairsToBound_Pairs
set_option autoImplicit false
section
section
open PairsToBound
open Turing Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.Seq Levels.Gen GeneralPieces MainTheoremForms

theorem PairsToBound.theRecursionHasLevels : TheRecursionHasLevels := by sorry
