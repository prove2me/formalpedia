-- Prove2me | Theorems.hex_c3.hex_23.Thm_CountKSatRate_Cert_roundS_eq
-- name    : CountKSatRate.Cert.roundS_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:17:39.909494+00:00
-- url     : https://prove2.me/theorems/c3234028-3d9f-42ab-848e-910e76f94046
-- title:
--   Cert: round S eq
-- statement:
--   `roundS` with its case distinctions written by eliminators.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSatRate/Cert.lean#L44-L50
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSatRate/Cert.lean#L44-L50

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9b.hex_3b.Def_CountKSatRate_Interfaces
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_b5.hex_0e.Def_PaddedDescent_F_CertA
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Definitions.hex_92.hex_6d.Def_PaddedDescent_F_CertSide
import Definitions.hex_fb.hex_b4.Def_PaddedDescent_F_CertGrid
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_98.hex_9d.Def_CountKSatRate_Cert
import Theorems.hex_42.hex_5c.Thm_Groundwork_PolyT_elim

set_option autoImplicit false
section
section
open CountKSatRate
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F PaddedDescent.F.CertTop
open WidthK (theta)
open CountKSatRate.Cert
variable {α σ : Type} [Enc α]
omit [Enc α]

theorem CountKSatRate.Cert.roundS_eq (step : σ → Option (σ × σ)) (val : σ → ℕ) (st : List σ × ℕ) :
    roundS step val st = st.1.head?.elim ([], st.2) fun s =>
      (step s).elim (st.1.tail, st.2 + val s) fun lh => (lh.1 :: lh.2 :: st.1.tail, st.2) := by sorry
