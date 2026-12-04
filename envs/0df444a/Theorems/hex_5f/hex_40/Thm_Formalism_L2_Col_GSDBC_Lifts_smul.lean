-- Prove2me | Theorems.hex_5f.hex_40.Thm_Formalism_L2_Col_GSDBC_Lifts_smul
-- name    : Formalism.L2.Col.GSDBC.Lifts.smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:17:02.263778+00:00
-- url     : https://prove2.me/theorems/5f40b7c3-3932-5da2-8638-52057035b31b
-- title:
--   Lifts: smul
-- statement:
--   The Lifts construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSSplit.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSSplit.lean#L79-L82

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] {ι : K →+* L}
  {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
open Formalism.L2.Col.GSDBC
variable {b}

theorem Formalism.L2.Col.GSDBC.Lifts.smul {A' : Module.End L S'.EqFun} {A : Module.End K S.EqFun} (hA : b.Lifts A' A) (a : K) :
    b.Lifts (ι a • A') (a • A) := by sorry
