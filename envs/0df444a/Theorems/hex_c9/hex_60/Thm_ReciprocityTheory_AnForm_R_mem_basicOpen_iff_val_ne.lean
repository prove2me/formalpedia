-- Prove2me | Theorems.hex_c9.hex_60.Thm_ReciprocityTheory_AnForm_R_mem_basicOpen_iff_val_ne
-- name    : ReciprocityTheory.AnForm.R.mem_basicOpen_iff_val_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:36:56.600618+00:00
-- url     : https://prove2.me/theorems/c960249a-9139-56e6-9aad-3a646ceb2971
-- title:
--   R: mem basic Open iff val ne
-- statement:
--   The R construction uses the mem basic Open iff val ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L11-L14

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section

theorem ReciprocityTheory.AnForm.R.mem_basicOpen_iff_val_ne {S : Scheme.{0}} (s : S ⟶ Spec (.of ℂ)) [LocallyOfFiniteType s]
    {U : S.Opens} (f : Γ(S, U)) (x : S) (hx : x ∈ U) (hc : IsClosed ({x} : Set S)) :
    x ∈ S.basicOpen f ↔ val s f x hx ≠ 0 := by sorry
