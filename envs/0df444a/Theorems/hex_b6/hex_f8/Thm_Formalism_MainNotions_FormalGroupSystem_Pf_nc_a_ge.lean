-- Prove2me | Theorems.hex_b6.hex_f8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_a_ge
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_a_ge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:49:27.451813+00:00
-- url     : https://prove2.me/theorems/b6f8b075-a316-5738-8d2e-4d522dab1434
-- title:
--   Pf: nc a ge
-- statement:
--   The Pf construction uses the nc a ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcSize.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcSize.lean#L17-L26

import Definitions.hex_9f.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcLgpLe
import Definitions.hex_4e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcSize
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
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_a_ge : (1 : ℝ) ≤ L.sc.a := by sorry
