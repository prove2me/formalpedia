-- Prove2me | Theorems.hex_4e.hex_71.Thm_Formalism_MainNotions_BridgeLemma_szf_finrankE
-- name    : Formalism.MainNotions.BridgeLemma.szf_finrankE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:26:28.182653+00:00
-- url     : https://prove2.me/theorems/4e711002-e6f2-4488-9f0c-5e25335e8bb7
-- title:
--   Bridge Lemma: szf finrank E
-- statement:
--   The Bridge Lemma construction uses the szf finrank E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBound.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBound.lean#L10-L13

import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open scoped nonZeroDivisors NumberField

theorem Formalism.MainNotions.BridgeLemma.szf_finrankE (D : D7) : Module.finrank ℚ D.host.E = 2 * D.R.f := by sorry
