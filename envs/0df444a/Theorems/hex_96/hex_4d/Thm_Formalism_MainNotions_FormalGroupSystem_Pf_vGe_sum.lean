-- Prove2me | Theorems.hex_96.hex_4d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGe_sum
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vGe_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:33:30.436114+00:00
-- url     : https://prove2.me/theorems/964db299-7114-4993-9219-71db53c9d52a
-- title:
--   Pf: v Ge sum
-- statement:
--   The Pf construction uses the v Ge sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L315-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L315-L322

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vGe_sum {j : ℕ} {ι : Type*} (s : Finset ι) (f : ι → X.Fm j) {g : ℝ} (h : ∀ i ∈ s, X.vGe j (f i) g) :
    X.vGe j (∑ i ∈ s, f i) g := by sorry
