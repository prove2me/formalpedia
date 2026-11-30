-- Prove2me | Theorems.hex_78.hex_1e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Eqv_TtL
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Eqv_TtL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:29:01.188708+00:00
-- url     : https://prove2.me/theorems/781ec3ef-2adb-429c-b2ed-b9a22cbe2a57
-- title:
--   Pf: Eqv Tt L
-- statement:
--   The Pf construction uses the Eqv Tt L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L244-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L244-L253

import Definitions.hex_d7.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InLatCSmulC
import Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable {X}
variable (X)
variable {X}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Eqv_TtL (hR : RestTmEquiv X) (J : ℕ) (i0 : X.Pl → ℕ) (F : X.Fm J) (hF : Eqv X J F) (vs : List X.Pl) :
    Eqv X J (TtL X J i0 vs F) := by sorry
