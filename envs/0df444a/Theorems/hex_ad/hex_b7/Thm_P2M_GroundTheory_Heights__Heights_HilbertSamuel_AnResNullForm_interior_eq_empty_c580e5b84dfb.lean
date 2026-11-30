-- Prove2me | Theorems.hex_ad.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_interior_eq_empty_c580e5b84dfb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_interior_eq_empty_c580e5b84dfb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:18:22.188749+00:00
-- url     : https://prove2.me/theorems/adb7ed78-20be-5b8f-be9d-c34ae1f510df
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form interior eq empty c580e5b84dfb: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form interior eq empty c580e5b84dfb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form interior eq empty c580e5b84dfb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Null Form interior eq empty c580e5b84dfb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResNullForm.lean#L98-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResNullForm.lean#L98-L167

import Mathlib
import Definitions.hex_33.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResNullForm
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_88.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResNullForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology Set
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResNullForm
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P J : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_interior_eq_empty_c580e5b84dfb (hND : NonvanishingDense.Statement) (R : AnRes P J e) (hP : IsArithVar P (e + 1))
    {G : MRing ι} {dG : K → ℕ} (hG : IsMultiHomog G dG) (hGP : G ∉ P) :
    interior {x | eval (R.lift x x) (map (Int.castRingHom ℂ) G) = 0} = ∅ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResNullForm».«interior_eq_empty» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_interior_eq_empty_c580e5b84dfb
