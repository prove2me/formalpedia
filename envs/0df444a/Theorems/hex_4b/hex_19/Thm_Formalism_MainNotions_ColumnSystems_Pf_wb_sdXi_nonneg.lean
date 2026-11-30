-- Prove2me | Theorems.hex_4b.hex_19.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_sdXi_nonneg
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wb_sdXi_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:15:54.182362+00:00
-- url     : https://prove2.me/theorems/4b1978a2-2101-5f7a-9b94-f93e3e862f7f
-- title:
--   Pf: wb sd Xi nonneg
-- statement:
--   The Pf construction uses the wb sd Xi nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WtBound.lean#L150-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WtBound.lean#L150-L150

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.wb_sdXi_nonneg (r a : ℕ) : (0 : ℚ) ≤ (sdXi r a : ℚ) := by sorry
