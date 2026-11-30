-- Prove2me | Theorems.hex_98.hex_4f.Thm_PaddedDescent_F_Top_foldl_capped_eq_iterate
-- name    : PaddedDescent.F.Top.foldl_capped_eq_iterate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T00:14:33.719186+00:00
-- url     : https://prove2.me/theorems/984f1873-bf9d-48db-b504-5b58c45209f4
-- title:
--   Top: foldl capped eq iterate
-- statement:
--   A fold that applies f and then a cut-off cp in every round equals the iterate of f, if the
--   cut-off leaves all iterates alone.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/Top.lean#L43-L52
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/Top.lean#L43-L52

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_65.hex_bf.Def_PaddedDescent_F_NSat
import Definitions.hex_78.hex_27.Def_ToTuring_EncLemmas
import Definitions.hex_a5.hex_05.Def_SparsifyWidthK_Step
import Definitions.hex_ed.hex_33.Def_SparsifyWidthK_SetAlg
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_20.hex_83.Def_SparsifyWidthK_ProgMain
import Definitions.hex_4f.hex_f8.Def_PaddedDescent_F_Top
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Top
open Finset Groundwork Groundwork.Prog
open Groundwork.Sparsify (PFml leaves rootP roundB round)
open WidthK (theta bsum leafC)
open WidthK.Prog (stepK)
open PaddedDescent.F.Mark (WfL occ nSat)

theorem PaddedDescent.F.Top.foldl_capped_eq_iterate {γ ι : Type} (cp f : γ → γ) (P : γ → Prop) (hcp : ∀ x, P x → cp x = x) (l : List ι) (a : γ)
    (h : ∀ i ≤ l.length, P (f^[i] a)) : l.foldl (fun st _ => cp (f st)) (cp a) = f^[l.length] a := by sorry
