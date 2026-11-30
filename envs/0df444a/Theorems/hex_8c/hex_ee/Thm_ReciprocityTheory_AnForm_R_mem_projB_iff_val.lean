-- Prove2me | Theorems.hex_8c.hex_ee.Thm_ReciprocityTheory_AnForm_R_mem_projB_iff_val
-- name    : ReciprocityTheory.AnForm.R.mem_projB_iff_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:36:56.17807+00:00
-- url     : https://prove2.me/theorems/8ceed8c2-c51e-5629-94b0-69c73b597ccd
-- title:
--   R: mem proj B iff val
-- statement:
--   The R construction uses the mem proj B iff val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L160-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L160-L167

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

theorem ReciprocityTheory.AnForm.R.mem_projB_iff_val (hD : IsMultiHomogIdeal D) (p : (k : K) → ι k) (y : projX P hP)
    (hy : y ∈ (chartOpen hP p).1) (hc : IsClosed ({y} : Set (projX P hP))) :
    y ∈ (projB P D hP : Set (projX P hP)) ↔
      ∀ f ∈ D, eval (fun q => val (toSpecC hP) (chartCoord hP p q) y hy) f = 0 := by sorry
