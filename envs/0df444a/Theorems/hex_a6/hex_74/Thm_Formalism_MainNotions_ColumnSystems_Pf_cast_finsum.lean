-- Prove2me | Theorems.hex_a6.hex_74.Thm_Formalism_MainNotions_ColumnSystems_Pf_cast_finsum
-- name    : Formalism.MainNotions.ColumnSystems.Pf.cast_finsum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:23:35.871051+00:00
-- url     : https://prove2.me/theorems/a6742222-95e5-5c5a-ae4a-f74e355efc23
-- title:
--   Pf: cast finsum
-- statement:
--   The Pf construction uses the cast finsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RankOnDigitsCast.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RankOnDigitsCast.lean#L9-L10

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_d3.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankOnDigitsCast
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

theorem Formalism.MainNotions.ColumnSystems.Pf.cast_finsum {α : Sort*} (f : α → ℕ) : ((∑ᶠ a, f a : ℕ) : ℚ) = ∑ᶠ a, (f a : ℚ) := by sorry
