-- Prove2me | Theorems.hex_8c.hex_b7.Thm_Formalism_MainNotions_BridgeLemma_span_ne_bot
-- name    : Formalism.MainNotions.BridgeLemma.span_ne_bot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:48:49.234749+00:00
-- url     : https://prove2.me/theorems/8cb78290-c48c-48b1-9bc4-1e63fe6ff99e
-- title:
--   Bridge Lemma: span ne bot
-- statement:
--   The Bridge Lemma construction uses the span ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L67-L69

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain
variable (K : Type) [Field K] [NumberField K]

theorem Formalism.MainNotions.BridgeLemma.span_ne_bot {g : ℕ} (hg : g.Prime) : Ideal.span {(g : ℤ)} ≠ ⊥ := by sorry
