-- Prove2me | Theorems.hex_5b.hex_90.Thm_P2M_GroundTheory_Heights__Heights_StandardDualBasePointFree_mConeMap_lin_15636f7684b5
-- name    : P2M_GroundTheory_Heights__Heights_StandardDualBasePointFree_mConeMap_lin_15636f7684b5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:54:57.176968+00:00
-- url     : https://prove2.me/theorems/5b90c733-f430-4ba7-a426-7190e6127fa1
-- title:
--   P2 M Ground Theory Heights  Heights Standard Dual Base Point Free m Cone Map lin 15636f7684b5: P2 M Ground Theory Heights  Heights Standard Dual Base Point Free m Cone Map lin 15636f7684b5
-- statement:
--   The P2 M Ground Theory Heights  Heights Standard Dual Base Point Free m Cone Map lin 15636f7684b5 construction uses the P2 M Ground Theory Heights  Heights Standard Dual Base Point Free m Cone Map lin 15636f7684b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStdBasePtFree.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStdBasePtFree.lean#L27-L33

import Mathlib
import Definitions.hex_89.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_SingleMemDualLatticeStandard
import Definitions.hex_5d.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualPtsOnPlane
import Definitions.hex_17.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStdBasePtFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StandardDualBasePointFree
open DualPointsOnPlane
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
omit [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StandardDualBasePointFree_mConeMap_lin_15636f7684b5 {Ω : Type} [Field Ω] (y : (Σ _ : Unit, T) → Ω) (a : T → ℤ) :
    mConeMap y (∑ t, C (a t) * X ⟨(), t⟩ : MRing (dualBlocks T)) =
      MvPolynomial.C (∑ t, (a t : Ω) * y ⟨(), t⟩) * MvPolynomial.X () := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StandardDualBasePointFree».«mConeMap_lin» := P2M_GroundTheory_Heights__Heights_StandardDualBasePointFree_mConeMap_lin_15636f7684b5
