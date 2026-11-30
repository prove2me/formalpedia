-- Prove2me | Theorems.hex_b6.hex_80.Thm_ReciprocityTheory_AnForm_R_WData_val_chartCoord
-- name    : ReciprocityTheory.AnForm.R.WData.val_chartCoord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:23:44.78071+00:00
-- url     : https://prove2.me/theorems/b68046ec-23ae-50bc-901b-27487cbfcbf1
-- title:
--   WData: val chart Coord
-- statement:
--   The WData construction uses the val chart Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L268-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L268-L282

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
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)

theorem ReciprocityTheory.AnForm.R.WData.val_chartCoord (c : w.Idx) (x : w.M) (hx : x ∈ w.src c) (p : (k : K) → ι k)
    (hp : w.π.base x.1 ∈ (chartOpen hP p).1) (q : Σ k, ι k) :
    val (toSpecC hP) (chartCoord hP p q) (w.π.base x.1) hp =
      affCoord p (fun q => eval (w.coord c x) (w.lift c q)) q := by sorry
