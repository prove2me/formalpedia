-- Prove2me | Theorems.hex_5b.hex_eb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_FF
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_FF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:29:22.202994+00:00
-- url     : https://prove2.me/theorems/5bebc529-6cae-5f30-a349-07b6ccbbbef8
-- title:
--   Pf: v Ge K FF
-- statement:
--   The Pf construction uses the v Ge K FF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L491-L506
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L491-L506

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_FF (v : X.Pl) (m : ℕ → X.G.Kf) (hm : ∀ l ∈ Icc 1 X.mm, X.vEqK (m l) (X.vm v l)) (j : ℕ)
    (hj : j ≤ X.mm) (x : Fin j × Fin (X.t + 1)) :
    X.vGeK (X.FF v m j x) ((muZ X.t (X.w v) j : ℤ) : ℝ) := by sorry
