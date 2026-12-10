-- Prove2me | Theorems.hex_4a.hex_67.Thm_Formalism_MainNotions_ColumnSystems_Pf_tgStdX_at
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tgStdX_at
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T01:03:34.016002+00:00
-- url     : https://prove2.me/theorems/4a67a38a-d64c-5e6a-bcfa-36c0eb1cf7f1
-- title:
--   Pf: tg Std X at
-- statement:
--   The Pf construction uses the tg Std X at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDVariableLastEqTopEnd.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDVariableLastEqTopEnd.lean#L25-L30

import Definitions.hex_60.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TgProdPlaces
import Definitions.hex_cb.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}

theorem Formalism.MainNotions.ColumnSystems.Pf.tgStdX_at (h2 : 2 ≤ numSeg X.TT) (L : LvDat C0 CE1 CE2 mu X β) (pl : TgPlace X) (b : Bool) (c : Fin (X.m + 1)) :
    tgStdX h2 L ((tgTop X pl, b), c) = tgStdE L pl b c := by sorry
