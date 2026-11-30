-- Prove2me | Theorems.hex_9b.hex_a9.Thm_ReciprocityTheory_AnForm_R_WData_val_t_mul
-- name    : ReciprocityTheory.AnForm.R.WData.val_t_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:33:00.128675+00:00
-- url     : https://prove2.me/theorems/9ba9528d-44bf-4a2e-88f9-0bef4ceaba1f
-- title:
--   WData: val t mul
-- statement:
--   The WData construction uses the val t mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ContinuousOnOfCharts.lean#L139-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ContinuousOnOfCharts.lean#L139-L149

import Definitions.hex_ab.hex_96.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemBasicOpenSecHomIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_bf.hex_39.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ContinuousOnOfCharts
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
attribute [local instance] WData.lft
variable (w : WData P D hP)

theorem ReciprocityTheory.AnForm.R.WData.val_t_mul (p : (k : K) → ι k) (i j : Fin (w.m p)) (x : w.M) (hi : x ∈ w.src ⟨p, i⟩)
    (hj : x ∈ w.src ⟨p, j⟩) (k : Fin (w.m p)) :
    val (w.π ≫ toSpecC hP) (w.t p i k) x.1 hi =
      val (w.π ≫ toSpecC hP) (w.t p j k) x.1 hj * val (w.π ≫ toSpecC hP) (w.t p i j) x.1 hi := by sorry
