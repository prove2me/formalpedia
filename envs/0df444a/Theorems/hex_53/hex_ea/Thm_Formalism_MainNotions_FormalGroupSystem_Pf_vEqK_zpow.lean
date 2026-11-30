-- Prove2me | Theorems.hex_53.hex_ea.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_zpow
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vEqK_zpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:27:10.72405+00:00
-- url     : https://prove2.me/theorems/53eaeb79-ea29-5c01-a068-c493643c072c
-- title:
--   Pf: v Eq K zpow
-- statement:
--   The Pf construction uses the v Eq K zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L295-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L295-L301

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vEqK_zpow (hfr : IsFractionRing X.G.O X.G.Kf) {x : X.G.Kf} {g : ℝ} (hx : X.vEqK x g) (k : ℤ) :
    X.vEqK (x ^ k) (k * g) := by sorry
