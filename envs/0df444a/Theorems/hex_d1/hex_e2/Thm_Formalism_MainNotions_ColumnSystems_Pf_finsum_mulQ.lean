-- Prove2me | Theorems.hex_d1.hex_e2.Thm_Formalism_MainNotions_ColumnSystems_Pf_finsum_mulQ
-- name    : Formalism.MainNotions.ColumnSystems.Pf.finsum_mulQ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:26:19.814679+00:00
-- url     : https://prove2.me/theorems/d1e26e8f-64c3-4d51-be65-771015c2ed49
-- title:
--   Pf: finsum mul Q
-- statement:
--   The Pf construction uses the finsum mul Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L160-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L160-L161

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

theorem Formalism.MainNotions.ColumnSystems.Pf.finsum_mulQ {α : Type*} (f : α → ℚ) (c : ℚ) : (∑ᶠ a, f a) * c = ∑ᶠ a, f a * c := by sorry
