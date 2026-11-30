-- Prove2me | Theorems.hex_62.hex_9c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_Int_iff
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.mem_Int_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:55:00.611266+00:00
-- url     : https://prove2.me/theorems/629c7bf9-6ed9-4a2f-b0ca-7e69caa7fa94
-- title:
--   Pf: mem Int iff
-- statement:
--   The Pf construction uses the mem Int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L19-L24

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.mem_Int_iff (j : ℕ) (F : X.Fm j) :
    F ∈ X.Int j ↔ (∀ c (L : (X.Pj j).Tup), (X.Pj j).IsLatTup L → F c L ∈ (X.Pj j).HtupW L) ∧ Eqv X j F := by sorry
