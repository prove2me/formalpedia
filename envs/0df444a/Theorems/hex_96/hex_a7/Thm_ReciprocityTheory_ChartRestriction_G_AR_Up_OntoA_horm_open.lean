-- Prove2me | Theorems.hex_96.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoA_horm_open
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA.horm_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:01:54.608027+00:00
-- url     : https://prove2.me/theorems/96a7614f-a4ab-5b3f-a765-832ace5ed6cc
-- title:
--   Onto A: horm open
-- statement:
--   The Onto A construction uses the horm open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/OntoStatementPfA.lean#L132-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/OntoStatementPfA.lean#L132-L186

import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_ac.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Hormander
import Definitions.hex_68.hex_e9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_MeasurableSetImageOfIsLocalHomeomorph
import Definitions.hex_c1.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_EventuallyDifferentiableAtOfContDiffAt
import Definitions.hex_7f.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfA
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA.horm_open (hU : IsOpen U) (S : EtaleStein n U) (hSz : S.z = Subtype.val)
    (ph : V n → ℝ) (F0 : V n → ℂ) (hr : V n → ℝ)
    (hph : ContDiffOn ℝ ∞ ph U) (hpsh : ∀ y ∈ U, ∀ ξ, 0 ≤ (leviV n (fun w => (ph w : ℂ)) y ξ).re)
    (hF0 : ContDiffOn ℝ ∞ F0 U) (hrc : ContinuousOn hr U) (hr0 : ∀ y ∈ U, 0 ≤ hr y)
    (hineq : ∀ y ∈ U, ∀ ξ : Fin n → ℂ,
      ‖∑ j, wdb n j F0 y * conj (ξ j)‖ ^ 2 ≤ hr y * (leviV n (fun w => (ph w : ℂ)) y ξ).re) :
    ∃ F : V n → ℂ, DifferentiableOn ℂ F U ∧
      ∫⁻ y in U, ENNReal.ofReal (‖F0 y - F y‖ ^ 2 * Real.exp (-ph y)) ≤
        ∫⁻ y in U, ENNReal.ofReal (hr y) * ENNReal.ofReal (Real.exp (-ph y)) := by sorry
