-- Prove2me | Theorems.hex_7c.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_nk_sdXi_le_sd
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nk_sdXi_le_sd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:05:34.726516+00:00
-- url     : https://prove2.me/theorems/7cb73d5b-6665-5d8b-ba69-ea67988e6b81
-- title:
--   Pf: nk sd Xi le sd
-- statement:
--   The Pf construction uses the nk sd Xi le sd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NotKept.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NotKept.lean#L30-L37

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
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

theorem Formalism.MainNotions.ColumnSystems.Pf.nk_sdXi_le_sd (m y : ℕ) (hm : 1 ≤ m) : sdXi m y ≤ sd m y := by sorry
