-- Prove2me | Theorems.hex_b7.hex_db.Thm_Formalism_MainNotions_BridgeLemma_disjoint_plOver
-- name    : Formalism.MainNotions.BridgeLemma.disjoint_plOver
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:11:07.790359+00:00
-- url     : https://prove2.me/theorems/b7db40b9-5d23-5dda-81a2-d1f55ce8e5b5
-- title:
--   Bridge Lemma: disjoint pl Over
-- statement:
--   The Bridge Lemma construction uses the disjoint pl Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L155-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L155-L166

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

theorem Formalism.MainNotions.BridgeLemma.disjoint_plOver {g g' : ℕ} (hg : g.Prime) (hg' : g'.Prime) (hne : g ≠ g') :
    Disjoint (plOver K g) (plOver K g') := by sorry
