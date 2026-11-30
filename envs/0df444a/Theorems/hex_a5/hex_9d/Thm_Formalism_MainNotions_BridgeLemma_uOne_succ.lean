-- Prove2me | Theorems.hex_a5.hex_9d.Thm_Formalism_MainNotions_BridgeLemma_uOne_succ
-- name    : Formalism.MainNotions.BridgeLemma.uOne_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:30:42.206568+00:00
-- url     : https://prove2.me/theorems/a59d19a0-c353-4910-8234-ee0f6120398b
-- title:
--   Bridge Lemma: u One succ
-- statement:
--   The Bridge Lemma construction uses the u One succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CfgTopFalseIff.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CfgTopFalseIff.lean#L22-L26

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

theorem Formalism.MainNotions.BridgeLemma.uOne_succ (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) (j : ℕ) (h : j < D.R.k) :
    uOne D u τ (j + 1) = (((D.hcW u τ).u ⟨j, h⟩ : ℚ) : ℝ) := by sorry
