-- Prove2me | Theorems.hex_ad.hex_6e.Thm_Formalism_MainNotions_BridgeLemma_finrank_hostF_eq
-- name    : Formalism.MainNotions.BridgeLemma.finrank_hostF_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:10:39.124805+00:00
-- url     : https://prove2.me/theorems/ad6e9105-d165-5b3e-9e28-876ecaccf310
-- title:
--   Bridge Lemma: finrank host F eq
-- statement:
--   The Bridge Lemma construction uses the finrank host F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L174-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NcardPrimesOverOfSplitsCompl.lean#L174-L176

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

theorem Formalism.MainNotions.BridgeLemma.finrank_hostF_eq : Module.finrank ℚ D.host.F = D.R.f := by sorry
