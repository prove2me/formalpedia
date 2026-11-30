-- Prove2me | Theorems.hex_cf.hex_d6.Thm_ReciprocityTheory_AnForm_R_mem_chartOpen_iff_val
-- name    : ReciprocityTheory.AnForm.R.mem_chartOpen_iff_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:28:06.840302+00:00
-- url     : https://prove2.me/theorems/cfd61a97-f3b6-5c1d-b97e-72e6b678f00e
-- title:
--   R: mem chart Open iff val
-- statement:
--   The R construction uses the mem chart Open iff val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L52-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L52-L89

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

theorem ReciprocityTheory.AnForm.R.mem_chartOpen_iff_val (p p' : (k : K) → ι k) (y : projX P hP)
    (hy : y ∈ (chartOpen hP p').1) (hc : IsClosed ({y} : Set (projX P hP))) :
    y ∈ (chartOpen hP p).1 ↔ ∀ k, val (toSpecC hP) (chartCoord hP p' ⟨k, p k⟩) y hy ≠ 0 := by sorry
