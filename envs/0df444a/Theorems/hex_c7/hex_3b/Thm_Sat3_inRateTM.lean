-- Prove2me | Theorems.hex_c7.hex_3b.Thm_Sat3_inRateTM
-- name    : Sat3.inRateTM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:35:59.548243+00:00
-- url     : https://prove2.me/theorems/c73b167b-8591-468d-bb22-d3155f3d445a
-- title:
--   Sat3: in Rate TM
-- statement:
--   ONE Turing machine decides 3-SAT on n variables within C·2^{C·n/(log₂(n+2))^{3/19}} steps.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/Main.lean#L121-L129
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/Main.lean#L121-L129

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_49.Def_ThreeSatRateStatement
import Definitions.hex_36.hex_bf.Def_PaddedDescent_RateLemmas
import Definitions.hex_bf.hex_57.Def_PaddedDescent_Reduce
import Definitions.hex_34.hex_d5.Def_PaddedDescent_F_Table
import Definitions.hex_61.hex_b9.Def_PaddedDescent_F_RebalF
import Definitions.hex_dd.hex_0a.Def_PaddedDescent_F_Expand
import Definitions.hex_d2.hex_21.Def_PaddedDescent_F_Descend
import Definitions.hex_5e.hex_46.Def_PaddedDescent_F_MarkSums
import Definitions.hex_2d.hex_24.Def_PaddedDescent_F_MarkLayers
import Definitions.hex_76.hex_fb.Def_PaddedDescent_F_MarkCode
import Definitions.hex_46.hex_0a.Def_PaddedDescent_F_MarkVal
import Definitions.hex_50.hex_61.Def_PaddedDescent_F_MarkProf
import Definitions.hex_87.hex_e3.Def_PaddedDescent_F_MarkPi
import Definitions.hex_94.hex_d5.Def_PaddedDescent_F_MarkSum
import Definitions.hex_0b.hex_18.Def_PaddedDescent_F_MarkSize
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Definitions.hex_ee.hex_92.Def_PaddedDescent_F_Eval
import Definitions.hex_4f.hex_f8.Def_PaddedDescent_F_Top
import Definitions.hex_1c.hex_35.Def_PaddedDescent_F_ArithSched
import Definitions.hex_b2.hex_24.Def_PaddedDescent_F_ArithA
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Definitions.hex_92.hex_6d.Def_PaddedDescent_F_CertSide
import Definitions.hex_fb.hex_b4.Def_PaddedDescent_F_CertGrid
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_b5.hex_0e.Def_PaddedDescent_F_CertA
import Definitions.hex_87.hex_0b.Def_PaddedDescent_Main
set_option autoImplicit false
section
open Sat3
open PaddedDescent PaddedDescent.F

theorem Sat3.inRateTM : InRateTM (3 / 19) := by sorry
