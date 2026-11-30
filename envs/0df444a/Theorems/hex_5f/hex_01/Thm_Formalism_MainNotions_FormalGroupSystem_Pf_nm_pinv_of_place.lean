-- Prove2me | Theorems.hex_5f.hex_01.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_pinv_of_place
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nm_pinv_of_place
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:08:04.044064+00:00
-- url     : https://prove2.me/theorems/5f01c8d1-69b7-5f3c-ac82-a8c8aa47687d
-- title:
--   Pf: nm pinv of place
-- statement:
--   The Pf construction uses the nm pinv of place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmPinvOfPlace.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmPinvOfPlace.lean#L32-L33

import Definitions.hex_d9.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NmNEqZero
import Definitions.hex_93.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NmPinvOfPlace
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
variable {p : ℕ} [hp : Fact p.Prime] {X : Sys p}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nm_pinv_of_place (Y : Pend X) (v : X.Pl) : (p : Y.Kc)⁻¹ ∉ Y.Oc := by sorry
