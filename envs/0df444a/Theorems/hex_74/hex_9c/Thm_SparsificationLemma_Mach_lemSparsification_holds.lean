-- Prove2me | Theorems.hex_74.hex_9c.Thm_SparsificationLemma_Mach_lemSparsification_holds
-- name    : SparsificationLemma.Mach.lemSparsification_holds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:02:30.803086+00:00
-- url     : https://prove2.me/theorems/749ce8c8-2f35-4949-8c91-ea4a378ad816
-- title:
--   Mach: lem Sparsification holds
-- statement:
--   Lemma 4: the Sparsification Lemma for clauses of at most 3 literals, with its time clause.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Main.lean#L100-L100
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Main.lean#L100-L100

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_bd.Def_SparsificationLemma_Defs
import Definitions.hex_6e.hex_45.Def_SparsificationLemma_Geo_Defs
import Definitions.hex_bb.hex_b5.Def_SparsificationLemma_Cal_Defs
import Definitions.hex_fd.hex_4b.Def_SparsificationLemma_Mach_Defs
import Definitions.hex_7a.hex_6a.Def_SparsificationLemma_StepSparsifyDefs
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_64.hex_d6.Def_SparsificationLemma_Len
import Definitions.hex_cf.hex_6f.Def_SparsificationLemma_Bound
import Definitions.hex_9c.hex_7f.Def_SparsificationLemma_Shrink
import Definitions.hex_8f.hex_91.Def_SparsificationLemma_Iface
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Definitions.hex_42.hex_20.Def_SparsificationLemma_Geo_Thr
import Definitions.hex_b4.hex_82.Def_SparsificationLemma_Geo_Tau
import Definitions.hex_aa.hex_21.Def_SparsificationLemma_Geo_Eps
import Definitions.hex_af.hex_ca.Def_SparsificationLemma_Geo_S
import Definitions.hex_3a.hex_58.Def_UniformInKStatement
import Definitions.hex_c4.hex_e6.Def_UniformInK_Top_Defs
import Definitions.hex_95.hex_50.Def_SparsificationLemma_Cal_Real
import Definitions.hex_ed.hex_81.Def_SparsificationLemma_Cal_Alpha
import Definitions.hex_a0.hex_d7.Def_SparsificationLemma_Cal_Beta
import Definitions.hex_31.hex_e1.Def_SparsificationLemma_Cal_Thr
import Definitions.hex_37.hex_82.Def_SparsificationLemma_Cal_Facts
import Definitions.hex_ae.hex_d2.Def_SparsificationLemma_Cal_Main
import Definitions.hex_85.hex_1f.Def_SparsificationLemma_Mach_Main
import Definitions.hex_ba.hex_8c.Def_SparsificationLemma_Mach_Full
import Definitions.hex_5e.hex_73.Def_SparsificationLemma_Mach_LemSparsification
import Definitions.hex_50.hex_92.Def_SparsificationLemma_TreeWalk_Walk
import Definitions.hex_95.hex_51.Def_SparsificationLemma_Nodes
import Definitions.hex_61.hex_fa.Def_SparsificationLemma_StepSparsify
import Definitions.hex_8a.hex_cf.Def_SparsificationLemma_Sketch
import Definitions.hex_48.hex_07.Def_SparsificationLemma_Main
set_option autoImplicit false
section
section
open SparsificationLemma SparsificationLemma.Mach

theorem SparsificationLemma.Mach.lemSparsification_holds : LemSparsification := by sorry
