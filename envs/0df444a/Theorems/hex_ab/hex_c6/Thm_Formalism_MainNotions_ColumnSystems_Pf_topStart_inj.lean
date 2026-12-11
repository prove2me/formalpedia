-- Prove2me | Theorems.hex_ab.hex_c6.Thm_Formalism_MainNotions_ColumnSystems_Pf_topStart_inj
-- name    : Formalism.MainNotions.ColumnSystems.Pf.topStart_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:56:12.982546+00:00
-- url     : https://prove2.me/theorems/abc6c99c-7954-5ef5-bf20-da3ed690bfee
-- title:
--   Pf: top Start inj
-- statement:
--   The Pf construction uses the top Start inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopOddNeEndAny.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopOddNeEndAny.lean#L66-L70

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

theorem Formalism.MainNotions.ColumnSystems.Pf.topStart_inj (X : Loc) : Function.Injective (topStart X) := by sorry
