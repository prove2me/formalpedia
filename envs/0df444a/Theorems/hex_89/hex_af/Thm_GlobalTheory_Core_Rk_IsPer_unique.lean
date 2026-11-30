-- Prove2me | Theorems.hex_89.hex_af.Thm_GlobalTheory_Core_Rk_IsPer_unique
-- name    : GlobalTheory.Core.Rk.IsPer.unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:35:53.573064+00:00
-- url     : https://prove2.me/theorems/89af5a70-3e35-5ea7-a30b-c2d311c4a320
-- title:
--   Is Per: unique
-- statement:
--   The Is Per construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L105-L106

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions
variable (D : D7) (u : D.what₂.Word)
variable (Am : AmbForm D (RowSide.sharp D))

theorem GlobalTheory.Core.Rk.IsPer.unique {e e'} (h : IsPer D u Am e) (h' : IsPer D u Am e') : e = e' := by sorry
