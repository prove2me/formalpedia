-- Prove2me | Theorems.hex_8f.hex_2f.Thm_Formalism_MainNotions_ColumnSystems_Pf_nUp_of_std
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nUp_of_std
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:11:27.233669+00:00
-- url     : https://prove2.me/theorems/8f2ff1d4-ddb4-57f4-b7f9-c3837c7e05dd
-- title:
--   Pf: n Up of std
-- statement:
--   The Pf construction uses the n Up of std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseThresholdRatioConsecutive.lean#L168-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseThresholdRatioConsecutive.lean#L168-L209

import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
import Definitions.hex_5a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseThresholdRatioConsecutive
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

theorem Formalism.MainNotions.ColumnSystems.Pf.nUp_of_std {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ}
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 1 X) :
    NUpAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
