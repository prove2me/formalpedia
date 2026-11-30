-- Prove2me | Theorems.hex_8b.hex_a4.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_colH_zero
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Col.colH_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:04:55.202262+00:00
-- url     : https://prove2.me/theorems/8ba4356a-562c-5d00-9d17-0c69cdf18144
-- title:
--   Col: col H zero
-- statement:
--   The Col construction uses the col H zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NotCostlyZero.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NotCostlyZero.lean#L33-L35

import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.Col.colH_zero (c : ℤ) : colH (0 : Fin K → ℤ) c = if c ≤ 0 then K else 0 := by sorry
