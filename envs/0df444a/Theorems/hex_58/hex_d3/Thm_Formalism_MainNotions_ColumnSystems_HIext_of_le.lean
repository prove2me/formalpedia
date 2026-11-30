-- Prove2me | Theorems.hex_58.hex_d3.Thm_Formalism_MainNotions_ColumnSystems_HIext_of_le
-- name    : Formalism.MainNotions.ColumnSystems.HIext.of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:48:59.96658+00:00
-- url     : https://prove2.me/theorems/58d3935e-2884-5317-85ae-ecf2be113a1e
-- title:
--   HIext: of le
-- statement:
--   The HIext construction uses the of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSystems.lean#L344-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSystems.lean#L344-L346

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.HIext.of_le {C0 CYb Cde Ck CD Cb xa xb : ℝ} {X : Loc} (h : WindowHypotheses C0 CYb Cde Ck CD Cb X)
    (ha : xa ≤ 2 * X.J0 C0) (hb : xb ≤ 2 * X.J0 C0) (hw : InWin xa xb X) : HIext C0 CYb Cde Ck CD Cb X := by sorry
