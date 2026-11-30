-- Prove2me | Theorems.hex_50.hex_7d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_entry_mem
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.entry_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:23:04.527066+00:00
-- url     : https://prove2.me/theorems/507d3c02-1464-58d3-941d-537915ec8eef
-- title:
--   Pf: entry mem
-- statement:
--   The Pf construction uses the entry mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L206-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean#L206-L239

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.entry_mem (D : Formalism.BasicNotions.D7) (Y : Pend X) (hA : admitted D X Y) {j : ℕ} (hj : j < X.mm) (i0 : X.Pl → ℕ) (g : ℝ)
    (hi0 : ∀ v, i0 v ≤ X.G.P.r) (hE : EntB X Y j i0 g) (G : X.Fm j) (hG : G ∈ X.Int j) (c' : X.Lv.comp (j + 1))
    (L' L'' : (X.Pj (j + 1)).Tup) (hL' : (X.Pj (j + 1)).IsLatTup L') (hrel : ERel X (j + 1) i0 L'' L') :
    (∏ v : X.Pl, pN X (j + 1) i0 v) • X.Kz j G c' L'' ∈
      scale (X.vsc (g - X.dG j)) ((X.Pj (j + 1)).HtupW L') := by sorry
