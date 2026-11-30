-- Prove2me | Theorems.hex_c9.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_mul_finsumQ
-- name    : Formalism.MainNotions.ColumnSystems.Pf.mul_finsumQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:08.666233+00:00
-- url     : https://prove2.me/theorems/c925d889-e22b-54b6-be59-0c2c988a0358
-- title:
--   Pf: mul finsum Q
-- statement:
--   The Pf construction uses the mul finsum Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L163-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L163-L164

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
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
open Formalism.MainNotions.G Function

theorem Formalism.MainNotions.ColumnSystems.Pf.mul_finsumQ {α : Type*} (f : α → ℚ) (c : ℚ) : c * (∑ᶠ a, f a) = ∑ᶠ a, c * f a := by sorry
