-- Prove2me | Theorems.hex_69.hex_3f.Thm_PositivityTheory_UnitarySelfGeneration_GF_fl_mul
-- name    : PositivityTheory.UnitarySelfGeneration.GF.fl_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:55:32.463739+00:00
-- url     : https://prove2.me/theorems/693fb797-b52e-52fd-a4d6-89c4d6de5561
-- title:
--   GF: fl mul
-- statement:
--   The GF construction uses the fl mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LGenflagLU.lean#L207-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LGenflagLU.lean#L207-L210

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

theorem PositivityTheory.UnitarySelfGeneration.GF.fl_mul (M C : Matrix (Fin r) (Fin r) F) (hC : Up C) (h0 : C.det ≠ 0) (i : ℕ) : fl (M * C) i = fl M i := by sorry
