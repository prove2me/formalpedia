-- Prove2me | Theorems.hex_c1.hex_83.Thm_ClauseBound_Inst_Half_stVal_all
-- name    : ClauseBound.Inst.Half.stVal_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:54:56.226829+00:00
-- url     : https://prove2.me/theorems/c1832a65-9234-425e-a65c-3e52064165f2
-- title:
--   Half: st Val all
-- statement:
--   With a pad that is long enough, the programs return the entries of the matrices.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/HalfAll.lean#L26-L26
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/HalfAll.lean#L26-L26

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_91.hex_0d.Def_ClauseBound_Inst_HalfSpec
import Definitions.hex_06.hex_ab.Def_ClauseBound_Inst_HalfFact
import Definitions.hex_43.hex_3c.Def_ClauseBound_Inst_HalfLabs
import Definitions.hex_c4.hex_63.Def_ClauseBound_Inst_HalfEnc
import Definitions.hex_f8.hex_8a.Def_ClauseBound_Inst_HalfPad
import Definitions.hex_e8.hex_c2.Def_ClauseBound_Inst_HalfPar
import Definitions.hex_a6.hex_db.Def_ClauseBound_Inst_HalfAll
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half

theorem ClauseBound.Inst.Half.stVal_all : StVal := by sorry
