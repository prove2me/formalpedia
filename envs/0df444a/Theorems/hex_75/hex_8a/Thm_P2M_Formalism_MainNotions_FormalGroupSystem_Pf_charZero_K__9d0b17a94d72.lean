-- Prove2me | Theorems.hex_75.hex_8a.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_charZero_K__9d0b17a94d72
-- name    : P2M_Formalism_MainNotions_FormalGroupSystem_Pf_charZero_K__9d0b17a94d72
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:45:26.938251+00:00
-- url     : https://prove2.me/theorems/758a8436-4f35-4d85-bcab-4f9fa334acf7
-- title:
--   P2 M Formalism Main Notions Formal Group System Pf char Zero K  9d0b17a94d72: P2 M Formalism Main Notions Formal Group System Pf char Zero K  9d0b17a94d72
-- statement:
--   The P2 M Formalism Main Notions Formal Group System Pf char Zero K  9d0b17a94d72 construction uses the P2 M Formalism Main Notions Formal Group System Pf char Zero K  9d0b17a94d72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NatCastInvMemRp.lean#L74-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NatCastInvMemRp.lean#L74-L84

import Definitions.hex_a8.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InClassOfExp
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK

theorem P2M_Formalism_MainNotions_FormalGroupSystem_Pf_charZero_K__9d0b17a94d72 (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K'] : CharZero K' := by sorry

alias «Formalism».«MainNotions».«FormalGroupSystem».«Pf».«charZero_K'» := P2M_Formalism_MainNotions_FormalGroupSystem_Pf_charZero_K__9d0b17a94d72
