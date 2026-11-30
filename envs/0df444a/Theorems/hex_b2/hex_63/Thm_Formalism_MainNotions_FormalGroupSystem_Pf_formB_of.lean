-- Prove2me | Theorems.hex_b2.hex_63.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_formB_of
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.formB_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:23:08.763024+00:00
-- url     : https://prove2.me/theorems/b26308a4-ee29-5643-b2c2-412c2f93fe89
-- title:
--   Pf: form B of
-- statement:
--   The Pf construction uses the form B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L255-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L255-L277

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.formB_of (D : Formalism.BasicNotions.D7) (Y : Pend X) (hA : admitted D X Y) (hR : RestTmEquiv X) : FormB X Y := by sorry
