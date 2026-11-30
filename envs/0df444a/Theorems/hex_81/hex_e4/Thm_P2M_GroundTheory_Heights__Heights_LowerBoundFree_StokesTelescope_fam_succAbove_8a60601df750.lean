-- Prove2me | Theorems.hex_81.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_succAbove_8a60601df750
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_succAbove_8a60601df750
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:37:16.359382+00:00
-- url     : https://prove2.me/theorems/81e40f91-4c3a-5a01-8610-e94a79c6dedf
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope fam succ Above 8a60601df750: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope fam succ Above 8a60601df750
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope fam succ Above 8a60601df750 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Telescope fam succ Above 8a60601df750 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L159-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesTelescope.lean#L159-L176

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_succAbove_8a60601df750 (A A' : HermLine ι) (D i : ℕ) (hi : i < D + 1) (k : ℕ) (hk : k = i ∨ k = i + 1) :
    fam A A' (D + 1) k ∘ (⟨i, hi⟩ : Fin (D + 1)).succAbove = fam A A' D i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesTelescope».«fam_succAbove» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_succAbove_8a60601df750
