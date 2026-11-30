-- Prove2me | Theorems.hex_a6.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_prod_le_fsH_pow_00fa2c4a48e9
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_prod_le_fsH_pow_00fa2c4a48e9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:02:02.602851+00:00
-- url     : https://prove2.me/theorems/a6d77bae-51e1-50b8-9db7-b345c52919bb
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof prod le fs H pow 00fa2c4a48e9: P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof prod le fs H pow 00fa
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof prod le fs H pow 00fa2c4a48e9 construction uses the P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof prod le fs H pow 00fa2c4a48e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PNmSmallIntoFS.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PNmSmallIntoFS.lean#L96-L100

import Mathlib
import Definitions.hex_29.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StNmSmallIntoFS
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_4e.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricMaxComparison
import Definitions.hex_a0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PNmSmallIntoFS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_prod_le_fsH_pow_00fa2c4a48e9 (z : (Σ k, ι k) → ℂ) (c : ∀ k, ι k) (d : ℕ) :
    ∏ k, ‖z ⟨k, c k⟩‖ ^ d ≤ (fsH ι).h z ^ d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«NmSmallIntoFSProof».«prod_le_fsH_pow» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_prod_le_fsH_pow_00fa2c4a48e9
