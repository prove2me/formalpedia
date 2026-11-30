-- Prove2me | Theorems.hex_d0.hex_22.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_congr_blocks_d3122d79b631
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_congr_blocks_d3122d79b631
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:55.560911+00:00
-- url     : https://prove2.me/theorems/d022335b-593b-5be1-be8f-7cc3d003379c
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope fam congr blocks d3122d79b631: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope fam congr blocks d3122d79b631
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope fam congr blocks d3122d79b631 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope fam congr blocks d3122d79b631 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L133-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L133-L154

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_congr_blocks_d3122d79b631 (hI : IsIntersectionFamily I) {P : Ideal (MRing ι)} {n : ℕ} (hP : IsArithVar P (n + 1))
    (L : Fin n → HermLine ι) (hL : ∀ j, IsSmoothHerm (L j)) {X Y : HermLine ι} (hX : IsSmoothHerm X)
    (hY : IsSmoothHerm Y) (ha : X.a = Y.a) (hh : ∀ z, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → X.h z = Y.h z) :
    I P (n + 1) (Fin.snoc L X) = I P (n + 1) (Fin.snoc L Y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesTelescope».«fam_congr_blocks» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_congr_blocks_d3122d79b631
