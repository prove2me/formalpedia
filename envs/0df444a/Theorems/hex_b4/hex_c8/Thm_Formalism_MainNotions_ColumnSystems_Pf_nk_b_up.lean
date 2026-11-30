-- Prove2me | Theorems.hex_b4.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_nk_b_up
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nk_b_up
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:05:23.213611+00:00
-- url     : https://prove2.me/theorems/b4c81b3b-fd7b-5b07-a114-0232c4253d9c
-- title:
--   Pf: nk b up
-- statement:
--   The Pf construction uses the nk b up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NotKept.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NotKept.lean#L9-L17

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

theorem Formalism.MainNotions.ColumnSystems.Pf.nk_b_up (r y : ℕ) : (sdXi r y : ℝ) ≤ ((y : ℝ) + r) ^ (r - 1) * ((r - 1).factorial : ℝ)⁻¹ := by sorry
