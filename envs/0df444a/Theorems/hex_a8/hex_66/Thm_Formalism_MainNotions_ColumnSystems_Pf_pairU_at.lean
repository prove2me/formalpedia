-- Prove2me | Theorems.hex_a8.hex_66.Thm_Formalism_MainNotions_ColumnSystems_Pf_pairU_at
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pairU_at
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:51:13.749169+00:00
-- url     : https://prove2.me/theorems/a866037a-67d6-5eb2-b060-5ebb5bca0c08
-- title:
--   Pf: pair U at
-- statement:
--   The Pf construction uses the pair U at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KeptBlocksOfSLine.lean#L41-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KeptBlocksOfSLine.lean#L41-L124

import Definitions.hex_c6.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfUSLines
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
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

theorem Formalism.MainNotions.ColumnSystems.Pf.pairU_at {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ}
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 1 X) :
    PairUAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
