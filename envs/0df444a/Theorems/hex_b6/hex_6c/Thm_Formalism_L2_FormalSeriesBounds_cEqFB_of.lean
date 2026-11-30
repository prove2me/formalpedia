-- Prove2me | Theorems.hex_b6.hex_6c.Thm_Formalism_L2_FormalSeriesBounds_cEqFB_of
-- name    : Formalism.L2.FormalSeriesBounds.cEqFB_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:30:25.235522+00:00
-- url     : https://prove2.me/theorems/b66c63e1-2fe2-5920-88b3-23637acb1c8e
-- title:
--   Formal Series Bounds: c Eq FB of
-- statement:
--   The Formal Series Bounds construction uses the c Eq FB of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqOf.lean#L162-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqOf.lean#L162-L237

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_84.hex_5e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartTop
import Definitions.hex_7d.hex_53.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds PartialDerivEval
variable {C : Type} [Field C]
open RowTiePCEq

theorem Formalism.L2.FormalSeriesBounds.cEqFB_of (hS : CEqSumSt) (hD : CEqDerSt) : CEqFBSt := by sorry
