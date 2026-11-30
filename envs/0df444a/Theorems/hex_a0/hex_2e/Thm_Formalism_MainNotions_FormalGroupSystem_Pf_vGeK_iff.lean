-- Prove2me | Theorems.hex_a0.hex_2e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_iff
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:02:28.683452+00:00
-- url     : https://prove2.me/theorems/a02e95c2-4852-45b6-b7c9-13b46b78262e
-- title:
--   Pf: v Ge K iff
-- statement:
--   The Pf construction uses the v Ge K iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L45-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L45-L54

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_iff {x : X.G.Kf} {g : ℝ} :
    X.vGeK x g ↔ ∃ a : X.G.O, X.vsc g * algebraMap X.G.O X.G.Kf a = x := by sorry
