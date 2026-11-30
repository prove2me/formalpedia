-- Prove2me | Theorems.hex_aa.hex_be.Thm_Formalism_MainNotions_S_Pv_HH_prod_max_inv_le
-- name    : Formalism.MainNotions.S.Pv.HH.prod_max_inv_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:40:12.816606+00:00
-- url     : https://prove2.me/theorems/aabeeab2-99a5-598c-b32e-30d7dc238431
-- title:
--   HH: prod max inv le
-- statement:
--   The HH construction uses the prod max inv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/HHInt.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/HHInt.lean#L28-L34

import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_63.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.MainNotions.S.Pv.HH.prod_max_inv_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 < x i) (h1 : 1 ≤ ∏ i, x i) :
    ∏ i, max 1 (x i)⁻¹ ≤ ∏ i, max 1 (x i) := by sorry
