-- Prove2me | Theorems.hex_cb.hex_b1.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_kernel_sum_of_class_data
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.kernel_sum_of_class_data
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:24:20.93731+00:00
-- url     : https://prove2.me/theorems/cbb1f034-95a9-55b6-ae85-87696c08d874
-- title:
--   Pf: kernel sum of class data
-- statement:
--   The Pf construction uses the kernel sum of class data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L197-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L197-L204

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.kernel_sum_of_class_data (D : Formalism.BasicNotions.D7) (Y : Pend X) (h4 : ArchimedeanSignatureMatching D X Y) {j : ℕ} (hj : j < X.mm) :
    ∃ cK : Y.Kc, cK ∈ Y.Oc ∧ ∃ (Cl Yb : Type) (_ : Fintype Cl) (_ : Fintype Yb) (wt : Cl → ℕ) (La : Cl → Yb → X.Lt j),
      KSum Y j cK Cl Yb wt La := by sorry
