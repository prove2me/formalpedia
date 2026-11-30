-- Prove2me | Theorems.hex_6f.hex_97.Thm_ClauseBound_Inst_Rec_nbF_polyT
-- name    : ClauseBound.Inst.Rec.nbF_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T22:35:47.497281+00:00
-- url     : https://prove2.me/theorems/6f974daa-bd06-4ca0-8da5-bacd46d7a671
-- title:
--   Rec: nb F poly T
-- statement:
--   The Rec construction uses the nb F poly T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/RecArith.lean#L248-L249
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Inst/RecArith.lean#L248-L249

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_24.hex_71.Def_ClauseBound_Alg_Data
import Definitions.hex_5b.hex_f4.Def_ClauseBound_Rec_Defs
import Definitions.hex_d8.hex_24.Def_ClauseBound_Rec_CountRow
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_c2.hex_31.Def_ClauseBound_Inst_RecArith
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Rec
open Finset Polynomial Groundwork PaddedDescent.F ClauseBound.Rec
variable {α β : Type} [Enc α] [Enc β]

theorem ClauseBound.Inst.Rec.nbF_polyT {lam h b : α → ℕ} (hl : Unary lam) (hh : PolyT h) (hb : PolyT b) : PolyT fun x => nbF (lam x) (h x) (b x) := by sorry
