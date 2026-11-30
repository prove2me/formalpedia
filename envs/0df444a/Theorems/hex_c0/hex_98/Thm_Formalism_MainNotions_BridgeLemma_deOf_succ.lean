-- Prove2me | Theorems.hex_c0.hex_98.Thm_Formalism_MainNotions_BridgeLemma_deOf_succ
-- name    : Formalism.MainNotions.BridgeLemma.deOf_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:58:33.69562+00:00
-- url     : https://prove2.me/theorems/c098fbf3-33d1-404e-9394-6e1d4f0ab95a
-- title:
--   Bridge Lemma: de Of succ
-- statement:
--   The Bridge Lemma construction uses the de Of succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CfgTopFalseIff.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CfgTopFalseIff.lean#L95-L99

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

theorem Formalism.MainNotions.BridgeLemma.deOf_succ (D : D7) (u : D.what₂.Word) (l : ℕ) (h : l < D.R.k - 2) :
    deOf D u (l + 1) = if D.s.letter u ⟨l, h⟩ then 1 else 0 := by sorry
