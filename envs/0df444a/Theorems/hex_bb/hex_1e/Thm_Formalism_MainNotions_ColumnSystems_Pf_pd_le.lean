-- Prove2me | Theorems.hex_bb.hex_1e.Thm_Formalism_MainNotions_ColumnSystems_Pf_pd_le
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pd_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:53:56.725482+00:00
-- url     : https://prove2.me/theorems/bb1e716a-469d-52f1-b36e-041867cac8b9
-- title:
--   Pf: pd le
-- statement:
--   The Pf construction uses the pd le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopOddNeEndAny.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopOddNeEndAny.lean#L78-L80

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

theorem Formalism.MainNotions.ColumnSystems.Pf.pd_le (hD : D1num X) (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) :
    X.p ^ (segDists X.TT j).get i ≤ X.p ^ segG X.TT j := by sorry
