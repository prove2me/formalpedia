-- Prove2me | Theorems.hex_6b.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_norm_eval_le_fs_2a2d97ce9c1f
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_norm_eval_le_fs_2a2d97ce9c1f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:53.681131+00:00
-- url     : https://prove2.me/theorems/6bbae7ec-a7f7-5c4f-b71a-7b668cdeb811
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof norm eval le fs 2a2d97ce9c1f: P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof norm eval le fs 2a2d97
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof norm eval le fs 2a2d97ce9c1f construction uses the P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof norm eval le fs 2a2d97ce9c1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PNmSmallIntoFS.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PNmSmallIntoFS.lean#L102-L106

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

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_norm_eval_le_fs_2a2d97ce9c1f {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) {G : MRing ι} {d : ℕ}
    (hG : IsMultiHomog G (fun _ => d)) :
    ‖eval z (map (Int.castRingHom ℂ) G)‖ ≤ coeffNorm G * (fsH ι).h z ^ d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«NmSmallIntoFSProof».«norm_eval_le_fs» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_norm_eval_le_fs_2a2d97ce9c1f
