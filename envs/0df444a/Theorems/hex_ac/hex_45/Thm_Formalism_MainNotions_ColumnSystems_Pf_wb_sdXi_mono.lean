-- Prove2me | Theorems.hex_ac.hex_45.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_sdXi_mono
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wb_sdXi_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:15:52.532135+00:00
-- url     : https://prove2.me/theorems/ac450b89-1a6c-537b-9de2-52a7a2b09859
-- title:
--   Pf: wb sd Xi mono
-- statement:
--   The Pf construction uses the wb sd Xi mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WtBound.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WtBound.lean#L146-L148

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

theorem Formalism.MainNotions.ColumnSystems.Pf.wb_sdXi_mono (r : ℕ) {a b : ℕ} (h : a ≤ b) : (sdXi r a : ℚ) ≤ (sdXi r b : ℚ) := by sorry
