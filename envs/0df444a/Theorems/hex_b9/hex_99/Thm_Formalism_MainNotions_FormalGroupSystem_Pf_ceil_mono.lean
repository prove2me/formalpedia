-- Prove2me | Theorems.hex_b9.hex_99.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ceil_mono
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ceil_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:21:46.771737+00:00
-- url     : https://prove2.me/theorems/b99937e3-f2b0-5727-af6e-7e8195957f47
-- title:
--   Pf: ceil mono
-- statement:
--   The Pf construction uses the ceil mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L82-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L82-L83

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ceil_mono {g g' : ℝ} (h : g' ≤ g) : ⌈g' * (X.eO : ℝ)⌉ ≤ ⌈g * (X.eO : ℝ)⌉ := by sorry
