-- Prove2me | Theorems.hex_a2.hex_17.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_top_sub_top_le_883bfa0b0041
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_top_sub_top_le_883bfa0b0041
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:37:16.059615+00:00
-- url     : https://prove2.me/theorems/a217e5e8-d4a5-5a06-8b78-2e9be25d5399
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope top sub top le 883bfa0b0041: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope top sub top le 883bfa0b0041
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope top sub top le 883bfa0b0041 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope top sub top le 883bfa0b0041 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L237-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L237-L259

import Mathlib
import Definitions.hex_2d.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesStep
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_9c.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesTelescope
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.LowerBoundFree.StokesTelescope
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_top_sub_top_le_883bfa0b0041 (hS : StokesStep.Statement) (hI : IsIntersectionFamily I) {P : Ideal (MRing ι)} {n : ℕ}
    (hP : IsArithVar P (n + 1)) {A A' : HermLine ι} (hA : IsSemipositiveH P A) (hA' : IsSemipositiveH P A')
    (ha : A'.a = A.a) :
    I P (n + 1) (fun _ => A') - I P (n + 1) (fun _ => A) ≤ ((n + 1 : ℕ) : ℝ) *
      ptsIntegral P (fun (_ : Fin n) z => Real.log (A.h z)) (fun z => Real.log (A'.h z) - Real.log (A.h z)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesTelescope».«top_sub_top_le» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_top_sub_top_le_883bfa0b0041
