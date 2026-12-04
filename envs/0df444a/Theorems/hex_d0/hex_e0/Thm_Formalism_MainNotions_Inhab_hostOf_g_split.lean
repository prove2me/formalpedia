-- Prove2me | Theorems.hex_d0.hex_e0.Thm_Formalism_MainNotions_Inhab_hostOf_g_split
-- name    : Formalism.MainNotions.Inhab.hostOf_g_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:46:32.950215+00:00
-- url     : https://prove2.me/theorems/d0e0885b-ea2d-5523-9bd0-4ca283bb5c47
-- title:
--   Inhab: host Of g split
-- statement:
--   The Inhab construction uses the host Of g split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/GenSplit.lean#L48-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/GenSplit.lean#L48-L61

import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
import Definitions.hex_64.hex_62.Def_Formalism_SharpRestriction_InertJacobiLevels_GenSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {s B : ℕ} (A : Arith B (4 * (2 * s + 15) * 9 + 1))

theorem Formalism.MainNotions.Inhab.hostOf_g_split (u0 : _) (T Lw : ℕ) :
    ∀ k, (placesOver (hostOf A u0 T Lw).E ((hostOf A u0 T Lw).g k)).ncard =
      Module.finrank ℚ (hostOf A u0 T Lw).E := by sorry
