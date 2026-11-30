-- Prove2me | Theorems.hex_82.hex_c1.Thm_PaddedDescent_F_CertSide_side_cap
-- name    : PaddedDescent.F.CertSide.side_cap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:18:51.581102+00:00
-- url     : https://prove2.me/theorems/82c106ba-4bc2-400c-87c3-3b6b53e26d4b
-- title:
--   Cert Side: side cap
-- statement:
--   The Cert Side construction uses the side cap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/CertSide.lean#L149-L152
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/CertSide.lean#L149-L152

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_cc.hex_b3.Def_ToTuring_Poly_GridSide
import Definitions.hex_92.hex_6d.Def_PaddedDescent_F_CertSide
set_option autoImplicit false
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.CertSide
open Groundwork Groundwork.Prog Groundwork.Grid
variable {α : Type} [Enc α]

theorem PaddedDescent.F.CertSide.side_cap : Unary fun p : SideCtx × ℕ × ℕ => sideF.cap p.1 p.2.1 p.2.2 := by sorry
