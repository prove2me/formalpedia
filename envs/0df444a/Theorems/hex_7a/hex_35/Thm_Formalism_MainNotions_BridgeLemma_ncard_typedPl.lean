-- Prove2me | Theorems.hex_7a.hex_35.Thm_Formalism_MainNotions_BridgeLemma_ncard_typedPl
-- name    : Formalism.MainNotions.BridgeLemma.ncard_typedPl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:49:40.489504+00:00
-- url     : https://prove2.me/theorems/7a353b10-94ee-59d9-8113-62817f262821
-- title:
--   Bridge Lemma: ncard typed Pl
-- statement:
--   The Bridge Lemma construction uses the ncard typed Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L189-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L189-L194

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
variable (D : D7)

theorem Formalism.MainNotions.BridgeLemma.ncard_typedPl (h0 : SplitsE D (D.host.g 0)) (h1 : SplitsE D (D.host.g 1)) : (typedPl D).ncard = 2 * D.R.f := by sorry
