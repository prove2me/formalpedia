-- Prove2me | Theorems.hex_4d.hex_65.Thm_GeneralPieces_GenF_Normal_DD_emb
-- name    : GeneralPieces.GenF.Normal.DD_emb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:36:24.941717+00:00
-- url     : https://prove2.me/theorems/4d6525a9-8ee7-4538-82a3-cdf6a148a2b9
-- title:
--   Normal: DD emb
-- statement:
--   The Normal construction uses the DD emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/GenF/Normal.lean#L107-L111
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/GenF/Normal.lean#L107-L111

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_76.hex_0a.Def_GeneralPieces_GenF_DDComm
import Definitions.hex_4a.hex_4e.Def_GeneralPieces_GenF_NormalL
import Definitions.hex_ec.hex_dc.Def_GeneralPieces_GenF_Normal
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson LaurentPolynomial

theorem GeneralPieces.GenF.Normal.DD_emb (rd : Bool) (i : X) (s : S) : DD rd i (emb s) = 0 := by sorry
