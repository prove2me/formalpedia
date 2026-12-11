-- Prove2me | Theorems.hex_db.hex_30.Thm_Formalism_MainNotions_ColumnSystems_Pf_topOdd_ne_endAny
-- name    : Formalism.MainNotions.ColumnSystems.Pf.topOdd_ne_endAny
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:56:36.006417+00:00
-- url     : https://prove2.me/theorems/db3052b3-66a0-57dd-9425-f3f895a7ae41
-- title:
--   Pf: top Odd ne end Any
-- statement:
--   The Pf construction uses the top Odd ne end Any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopOddNeEndAny.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopOddNeEndAny.lean#L72-L76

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

theorem Formalism.MainNotions.ColumnSystems.Pf.topOdd_ne_endAny (X : Loc) (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) (j' : Fin (numSeg X.TT)) :
    topOdd X j i ≠ topEnd X j' := by sorry
