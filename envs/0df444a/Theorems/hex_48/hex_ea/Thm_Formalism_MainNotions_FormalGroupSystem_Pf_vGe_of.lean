-- Prove2me | Theorems.hex_48.hex_ea.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGe_of
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vGe_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:29:29.542722+00:00
-- url     : https://prove2.me/theorems/48eaddcf-a8b3-50e8-a2f7-ebdd39924417
-- title:
--   Pf: v Ge of
-- statement:
--   The Pf construction uses the v Ge of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L51-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L51-L73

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vGe_of (Y : Pend X) {j : ℕ} {F : X.Fm j} {g : ℝ} (hE : Eqv X j F)
    (hv : ∀ c (L : (X.Pj j).Tup), (X.Pj j).IsLatTup L → F c L ∈ scale (X.vsc g) ((X.Pj j).HtupW L)) :
    X.vGe j F g := by sorry
