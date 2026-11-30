-- Prove2me | Theorems.hex_d1.hex_97.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_degZero_ff14df3609b4
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_degZero_ff14df3609b4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:38:23.703184+00:00
-- url     : https://prove2.me/theorems/d19788e7-869f-50de-be2b-40d1d556c361
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope fam deg Zero ff14df3609b4: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope fam deg Zero ff14df3609b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope fam deg Zero ff14df3609b4 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope fam deg Zero ff14df3609b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L116-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L116-L131

import Mathlib
import Definitions.hex_2d.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesStep
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_9c.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesTelescope
import Theorems.hex_bb.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_fam_degZero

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_degZero_ff14df3609b4 (hI : IsIntersectionFamily I) {P : Ideal (MRing ι)} {n : ℕ} (hP : IsArithVar P (n + 1))
    (L : Fin n → HermLine ι) (hL : ∀ j, IsSmoothHerm (L j)) (B : HermLine ι) (hB : IsSmoothHerm B)
    (hB0 : B.a = 0) :
    I P (n + 1) (Fin.snoc L B) =
      ptsIntegral P (fun j z => Real.log ((L j).h z)) fun z => Real.log (B.h z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesTelescope».«fam_degZero» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_degZero_ff14df3609b4
