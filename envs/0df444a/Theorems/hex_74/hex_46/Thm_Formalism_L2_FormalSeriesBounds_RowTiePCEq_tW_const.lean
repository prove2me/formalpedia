-- Prove2me | Theorems.hex_74.hex_46.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_tW_const
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePCEq.tW_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:05:03.037609+00:00
-- url     : https://prove2.me/theorems/74466c9b-d55c-47dd-b5b0-26c3c487a008
-- title:
--   Row Tie PCEq: t W const
-- statement:
--   The Row Tie PCEq construction uses the t W const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqOf.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqOf.lean#L86-L87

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
open Formalism.L2.FormalSeriesBounds.RowTiePCEq
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)]

theorem Formalism.L2.FormalSeriesBounds.RowTiePCEq.tW_const {t : ∀ g, I g → MvPowerSeries (I g) C} (ht : ∀ g c, MvPowerSeries.constantCoeff (t g c) = 0) :
    ∀ w, MvPowerSeries.constantCoeff (tW t w) = 0 := by sorry
