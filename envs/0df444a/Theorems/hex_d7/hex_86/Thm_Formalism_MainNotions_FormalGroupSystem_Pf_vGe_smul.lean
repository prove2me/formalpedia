-- Prove2me | Theorems.hex_d7.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGe_smul
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vGe_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:16:17.236596+00:00
-- url     : https://prove2.me/theorems/d7862dac-db70-42e6-bc48-38bb75440a6f
-- title:
--   Pf: v Ge smul
-- statement:
--   The Pf construction uses the v Ge smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L339-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L339-L357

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vGe_smul (hfr : IsFractionRing X.G.O X.G.Kf) {j : ℕ} {a : X.G.Kf} {F : X.Fm j} {g h : ℝ}
    (ha : X.vGeK a g) (hF : X.vGe j F h) : X.vGe j (a • F) (g + h) := by sorry
