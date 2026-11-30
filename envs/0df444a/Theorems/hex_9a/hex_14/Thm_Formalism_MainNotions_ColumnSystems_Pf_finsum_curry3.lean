-- Prove2me | Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_ColumnSystems_Pf_finsum_curry3
-- name    : Formalism.MainNotions.ColumnSystems.Pf.finsum_curry3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:23:10.081051+00:00
-- url     : https://prove2.me/theorems/9a140a2a-daca-5940-a645-656a7cee55ef
-- title:
--   Pf: finsum curry3
-- statement:
--   The Pf construction uses the finsum curry3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L29-L33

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

theorem Formalism.MainNotions.ColumnSystems.Pf.finsum_curry3 {α β γ : Type*} (F : α × β × γ → ℚ) (hfin : (support F).Finite) :
    ∑ᶠ z, F z = ∑ᶠ a, ∑ᶠ b, ∑ᶠ c, F (a, b, c) := by sorry
