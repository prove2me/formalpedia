-- Prove2me | Theorems.hex_9a.hex_af.Thm_ReciprocityTheory_AnForm_R_AffPres_mem_basicOpen_iff_eval
-- name    : ReciprocityTheory.AnForm.R.AffPres.mem_basicOpen_iff_eval
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:27:25.818395+00:00
-- url     : https://prove2.me/theorems/9aaf18ef-03d0-567f-9ebe-e0e3422eaf1d
-- title:
--   Aff Pres: mem basic Open iff eval
-- statement:
--   The Aff Pres construction uses the mem basic Open iff eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L20-L24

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
variable {W : Scheme.{0}} {s : W ⟶ Spec (.of ℂ)}

theorem ReciprocityTheory.AnForm.R.AffPres.mem_basicOpen_iff_eval [LocallyOfFiniteType s] (P : AffPres s)
    (g : MvPolynomial (Fin P.n) ℂ) (y : W) (hy : y ∈ P.V) (hc : IsClosed ({y} : Set W)) :
    y ∈ W.basicOpen (P.secHom g) ↔ eval (P.coord y hy) g ≠ 0 := by sorry
