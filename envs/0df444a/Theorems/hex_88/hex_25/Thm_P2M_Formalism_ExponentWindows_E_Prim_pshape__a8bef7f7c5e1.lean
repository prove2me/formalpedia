-- Prove2me | Theorems.hex_88.hex_25.Thm_P2M_Formalism_ExponentWindows_E_Prim_pshape__a8bef7f7c5e1
-- name    : P2M_Formalism_ExponentWindows_E_Prim_pshape__a8bef7f7c5e1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:35.647792+00:00
-- url     : https://prove2.me/theorems/8825c4a7-2d37-52ad-8a4b-125b0be82daf
-- title:
--   P2 M Formalism Exponent Windows E Prim pshape  a8bef7f7c5e1: P2 M Formalism Exponent Windows E Prim pshape  a8bef7f7c5e1
-- statement:
--   The P2 M Formalism Exponent Windows E Prim pshape  a8bef7f7c5e1 construction uses the P2 M Formalism Exponent Windows E Prim pshape  a8bef7f7c5e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEPrim.lean#L274-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEPrim.lean#L274-L277

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_Formalism_ExponentWindows_E_Prim_pshape__a8bef7f7c5e1 {B : Base O} {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ} (hB : PrimBase B ϖ e) (ell : ℕ) :
    B.PShape ell := by sorry

alias «Formalism».«ExponentWindows».«E».«Prim».«pshape'» := P2M_Formalism_ExponentWindows_E_Prim_pshape__a8bef7f7c5e1
