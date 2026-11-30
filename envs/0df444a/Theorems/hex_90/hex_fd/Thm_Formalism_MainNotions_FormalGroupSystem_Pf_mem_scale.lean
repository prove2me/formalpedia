-- Prove2me | Theorems.hex_90.hex_fd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_scale
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.mem_scale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:23:25.261359+00:00
-- url     : https://prove2.me/theorems/90fdac7e-997a-4d4f-bfb7-c762bd3977a3
-- title:
--   Pf: mem scale
-- statement:
--   The Pf construction uses the mem scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L14-L16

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
variable {O Kf V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V] [Module Kf V] [Module O V]
  [IsScalarTower O Kf V]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.mem_scale {c : Kf} {M : Submodule O V} {x : V} : x ∈ scale c M ↔ ∃ y ∈ M, c • y = x := by sorry
