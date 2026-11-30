-- Prove2me | Theorems.hex_52.hex_dd.Thm_PositivityTheory_UnitarySelfGeneration_GF_fl_mul_le
-- name    : PositivityTheory.UnitarySelfGeneration.GF.fl_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:41:17.553814+00:00
-- url     : https://prove2.me/theorems/52dd2180-75e6-4699-88c0-e57957dc301d
-- title:
--   GF: fl mul le
-- statement:
--   The GF construction uses the fl mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LGenflagLU.lean#L194-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LGenflagLU.lean#L194-L205

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_b7.hex_e9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflagLU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar Matrix
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.GF
variable {r : ℕ}
variable {F F' : Type} [Field F] [Field F']

theorem PositivityTheory.UnitarySelfGeneration.GF.fl_mul_le (M C : Matrix (Fin r) (Fin r) F) (hC : Up C) (i : ℕ) : fl (M * C) i ≤ fl M i := by sorry
