-- Prove2me | Theorems.hex_64.hex_57.Thm_GlobalTheory_Core_Rk_d0_eq
-- name    : GlobalTheory.Core.Rk.d0_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:51:43.765279+00:00
-- url     : https://prove2.me/theorems/64574897-fdac-4492-9599-6049372b40f0
-- title:
--   Rk: d0 eq
-- statement:
--   The Rk construction uses the d0 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/UnfoldingConstantsPos.lean#L69-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/UnfoldingConstantsPos.lean#L69-L69

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos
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
open Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace
variable (D : D7) (u : D.what₂.Word)

theorem GlobalTheory.Core.Rk.d0_eq : d0 D u = D.duS u := by sorry
