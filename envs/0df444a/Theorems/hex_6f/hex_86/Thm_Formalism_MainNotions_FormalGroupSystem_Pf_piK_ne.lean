-- Prove2me | Theorems.hex_6f.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_piK_ne
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.piK_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:56:44.351496+00:00
-- url     : https://prove2.me/theorems/6f86ba9a-c84b-4585-a098-8733b5be1a25
-- title:
--   Pf: pi K ne
-- statement:
--   The Pf construction uses the pi K ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L34-L37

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.piK_ne (hfr : IsFractionRing X.G.O X.G.Kf) : piK X ≠ 0 := by sorry
