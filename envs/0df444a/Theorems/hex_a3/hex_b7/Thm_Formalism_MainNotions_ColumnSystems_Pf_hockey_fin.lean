-- Prove2me | Theorems.hex_a3.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_hockey_fin
-- name    : Formalism.MainNotions.ColumnSystems.Pf.hockey_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:16.001181+00:00
-- url     : https://prove2.me/theorems/a3b727e0-25f7-54da-b2a9-a61d76b7f2cf
-- title:
--   Pf: hockey fin
-- statement:
--   The Pf construction uses the hockey fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L78-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L78-L97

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
open Classical

theorem Formalism.MainNotions.ColumnSystems.Pf.hockey_fin (r B : ℕ) (hr : 1 ≤ r) :
    ∑ᶠ jp : ℕ, (if jp ≤ B then (sdXi r (B - jp) : ℚ) else 0) = (sd r B : ℚ) := by sorry
