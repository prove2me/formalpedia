-- Prove2me | Theorems.hex_bf.hex_18.Thm_Formalism_MainNotions_ColumnSystems_Pf_sum_aMk
-- name    : Formalism.MainNotions.ColumnSystems.Pf.sum_aMk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:51:34.694535+00:00
-- url     : https://prove2.me/theorems/bf18a9cd-d7e3-50d2-9e4b-360234e41c61
-- title:
--   Pf: sum a Mk
-- statement:
--   The Pf construction uses the sum a Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopOddNeEndAny.lean#L173-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopOddNeEndAny.lean#L173-L192

import Definitions.hex_3f.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultMk
import Definitions.hex_f6.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny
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
variable {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.sum_aMk (C0 CE1 CE2 : ℝ) (β : GlobalTheory X) :
    ∑ a, multMk X β a • aMk C0 CE1 CE2 X a = ∑ j, bMk C0 CE1 CE2 X β j := by sorry
