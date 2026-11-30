-- Prove2me | Theorems.hex_6c.hex_15.Thm_Formalism_MainNotions_BridgeLemma_Vand_eq_vand
-- name    : Formalism.MainNotions.BridgeLemma.Vand_eq_vand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:14:21.721868+00:00
-- url     : https://prove2.me/theorems/6c156437-f519-448f-ab23-d94e1635687c
-- title:
--   Bridge Lemma: Vand eq vand
-- statement:
--   The Bridge Lemma construction uses the Vand eq vand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CfgTopFalseIff.lean#L194-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CfgTopFalseIff.lean#L194-L228

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset

theorem Formalism.MainNotions.BridgeLemma.Vand_eq_vand {p : ℕ} (x : ℕ → ℝ) (y : Fin p → ℝ) (h : ∀ a : Fin p, x (a.1 + 1) = y a) :
    Sz.Vand p x = vand y := by sorry
