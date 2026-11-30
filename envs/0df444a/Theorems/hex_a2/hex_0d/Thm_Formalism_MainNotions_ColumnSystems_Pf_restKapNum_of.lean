-- Prove2me | Theorems.hex_a2.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_restKapNum_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restKapNum_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:08:07.937108+00:00
-- url     : https://prove2.me/theorems/a20d2c34-f51f-595f-9957-b5d989c1e079
-- title:
--   Pf: rest Kap Num of
-- statement:
--   The Pf construction uses the rest Kap Num of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/BFFinal.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/BFFinal.lean#L13-L24

import Definitions.hex_25.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockEqSum
import Definitions.hex_7f.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFCoarse
import Definitions.hex_b3.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymbolFormOfOrthogonality
import Definitions.hex_c0.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BlockForm
import Definitions.hex_41.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf

theorem Formalism.MainNotions.ColumnSystems.Pf.restKapNum_of {D : Formalism.BasicNotions.D7} (h52 : Formalism.MainNotions.CovariantDegrees.FactorialUnitDecomposition D) (hO : RestOPlus) : RestKapNum := by sorry
