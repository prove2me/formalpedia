-- Prove2me | Theorems.hex_7a.hex_bf.Thm_Formalism_MainNotions_LemmaBAlt_B2_colH_pl
-- name    : Formalism.MainNotions.LemmaBAlt.B2.colH_pl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:52:01.139178+00:00
-- url     : https://prove2.me/theorems/7abf80bf-0ec5-555d-8d6f-33dcaeea6d8c
-- title:
--   B2: col H pl
-- statement:
--   The B2 construction uses the col H pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L710-L722
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L710-L722

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable {r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.colH_pl {mu : Fin (r + K) → ℤ} (hd : Dominant mu) (c : ℤ) :
    colH (fun a : Fin r => mu (Fin.castAdd K a)) c = min (colH mu c) r := by sorry
