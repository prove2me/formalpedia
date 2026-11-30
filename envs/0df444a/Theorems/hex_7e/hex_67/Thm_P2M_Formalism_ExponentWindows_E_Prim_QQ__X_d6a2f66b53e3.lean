-- Prove2me | Theorems.hex_7e.hex_67.Thm_P2M_Formalism_ExponentWindows_E_Prim_QQ__X_d6a2f66b53e3
-- name    : P2M_Formalism_ExponentWindows_E_Prim_QQ__X_d6a2f66b53e3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:35.367452+00:00
-- url     : https://prove2.me/theorems/7e6733b5-0e37-5265-a754-38c29857138d
-- title:
--   P2 M Formalism Exponent Windows E Prim QQ  X d6a2f66b53e3: P2 M Formalism Exponent Windows E Prim QQ  X d6a2f66b53e3
-- statement:
--   The P2 M Formalism Exponent Windows E Prim QQ  X d6a2f66b53e3 construction uses the P2 M Formalism Exponent Windows E Prim QQ  X d6a2f66b53e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEPrim.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEPrim.lean#L61-L69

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
variable {O : Type} [CommRing O]

theorem P2M_Formalism_ExponentWindows_E_Prim_QQ__X_d6a2f66b53e3 {B : Base O} (h3 : B.E3) (h1 : 1 ≤ B.ℓ) : QQ (B.ℓ : O) (B.φ X) B.ℓ := by sorry

alias «Formalism».«ExponentWindows».«E».«Prim».«QQ_φX» := P2M_Formalism_ExponentWindows_E_Prim_QQ__X_d6a2f66b53e3
