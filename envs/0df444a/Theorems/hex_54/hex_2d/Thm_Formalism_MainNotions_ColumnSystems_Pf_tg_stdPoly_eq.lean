-- Prove2me | Theorems.hex_54.hex_2d.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_stdPoly_eq
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tg_stdPoly_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T04:50:22.529332+00:00
-- url     : https://prove2.me/theorems/542d095d-2fa5-5f4d-9860-39c112062149
-- title:
--   Pf: tg std Poly eq
-- statement:
--   The Pf construction uses the tg std Poly eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDVariableLastEqTopEnd.lean#L66-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDVariableLastEqTopEnd.lean#L66-L126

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
variable (O : Type) [CommRing O] [IsDomain O]

theorem Formalism.MainNotions.ColumnSystems.Pf.tg_stdPoly_eq (h2 : 2 ≤ numSeg X.TT) (L : LvDat C0 CE1 CE2 mu X β) (j : Fin (numSeg X.TT)) :
    L.stdPoly O j = segMon O X j (tgStdX h2 L) := by sorry
