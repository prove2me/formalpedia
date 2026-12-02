-- Prove2me | Theorems.hex_9d.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_MetricLocalB_induct_ecf42be7fe2b
-- name    : P2M_GroundTheory_Heights__Heights_MetricLocalB_induct_ecf42be7fe2b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:42:29.408656+00:00
-- url     : https://prove2.me/theorems/9db584dd-c301-5370-ba45-f35bad054c92
-- title:
--   P2 M Ground Theory Heights  Heights Metric Local B induct ecf42be7fe2b: P2 M Ground Theory Heights  Heights Metric Local B induct ecf42be7fe2b
-- statement:
--   The P2 M Ground Theory Heights  Heights Metric Local B induct ecf42be7fe2b construction uses the P2 M Ground Theory Heights  Heights Metric Local B induct ecf42be7fe2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/MetricLocalB.lean#L18-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/MetricLocalB.lean#L18-L87

import Mathlib
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_ff.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterExtLocal
import Definitions.hex_ad.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedG
import Definitions.hex_36.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocalB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
open GroundTheory.Heights₂.Heights.MetricLocalB
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_MetricLocalB_induct_ecf42be7fe2b (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ)
    (hI : IsIntersectionFamily I) :
    ∀ (n : ℕ) (P : Ideal (MRing ι)) (L L' : Fin n → HermLine ι),
      IsArithVar P n → (∀ j, IsSmoothHerm (L j)) → (∀ j, IsSmoothHerm (L' j)) →
      (∀ j, (L j).a = (L' j).a) → (∀ j, ∀ z ∈ mcPts P, (L j).h z = (L' j).h z) →
      I P n L = I P n L'
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«MetricLocalB».«induct» := P2M_GroundTheory_Heights__Heights_MetricLocalB_induct_ecf42be7fe2b
