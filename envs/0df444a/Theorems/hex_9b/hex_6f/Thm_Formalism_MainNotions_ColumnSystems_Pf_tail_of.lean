-- Prove2me | Theorems.hex_9b.hex_6f.Thm_Formalism_MainNotions_ColumnSystems_Pf_tail_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tail_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:13:56.146419+00:00
-- url     : https://prove2.me/theorems/9b6f22a5-98d8-4c36-bb93-893c67f96e51
-- title:
--   Pf: tail of
-- statement:
--   The Pf construction uses the tail of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdStandardLarge.lean#L204-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdStandardLarge.lean#L204-L224

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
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

theorem Formalism.MainNotions.ColumnSystems.Pf.tail_of {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hCD : ChainDimAt) (hNB : NumBranchAt) (h880 : 880 ≤ C0)
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 1 X)
    (hP : PairCountAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (hW : NotKeptWtAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    TailAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
