-- Prove2me | Theorems.hex_67.hex_2e.Thm_Formalism_MainNotions_ColumnSystems_Pf_sTopRows_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.sTopRows_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:04.094484+00:00
-- url     : https://prove2.me/theorems/672e62d4-5772-5cd1-a50e-d741e37ee7b3
-- title:
--   Pf: s Top Rows of
-- statement:
--   The Pf construction uses the s Top Rows of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/UpperCountOfTopRows.lean#L105-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/UpperCountOfTopRows.lean#L105-L118

import Definitions.hex_8c.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RestCountUpOfSTop
import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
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
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.sTopRows_of {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hK : SecondKernelAtLevel C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    STopRowsAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
