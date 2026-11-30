-- Prove2me | Theorems.hex_7d.hex_85.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGe_mono
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vGe_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:15:30.324049+00:00
-- url     : https://prove2.me/theorems/7d858d12-eb43-4810-b322-9dc94f3f4582
-- title:
--   Pf: v Ge mono
-- statement:
--   The Pf construction uses the v Ge mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L324-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L324-L333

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vGe_mono (hfr : IsFractionRing X.G.O X.G.Kf) {j : ℕ} {F : X.Fm j} {g g' : ℝ} (h : g' ≤ g)
    (hF : X.vGe j F g) : X.vGe j F g' := by sorry
