-- Prove2me | Theorems.hex_6d.hex_40.Thm_P2M_GroundTheory_Heights__Heights_StandardModelDualRank_linIndep_05cf3734c663
-- name    : P2M_GroundTheory_Heights__Heights_StandardModelDualRank_linIndep_05cf3734c663
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T04:40:14.854668+00:00
-- url     : https://prove2.me/theorems/6d403191-9f06-474b-919c-88cb97ed5a6c
-- title:
--   P2 M Ground Theory Heights  Heights Standard Model Dual Rank lin Indep 05cf3734c663: P2 M Ground Theory Heights  Heights Standard Model Dual Rank lin Indep 05cf3734c663
-- statement:
--   The P2 M Ground Theory Heights  Heights Standard Model Dual Rank lin Indep 05cf3734c663 construction uses the P2 M Ground Theory Heights  Heights Standard Model Dual Rank lin Indep 05cf3734c663 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StandardModelDualRank.lean#L168-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StandardModelDualRank.lean#L168-L189

import Mathlib
import Definitions.hex_24.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_DualStdModelField
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_b4.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StandardModelDualRank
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField DualArithmeticVariety
noncomputable section
open GroundTheory.Heights₂.Heights.StandardModelDualRank
variable {K : Type} [Field K] {i : ℕ}
variable [NumberField K]
variable {T : Type}

theorem P2M_GroundTheory_Heights__Heights_StandardModelDualRank_linIndep_05cf3734c663 {n : ℕ} (B : Module.Basis (Fin n) ℚ K) (Φ₀ : Type) [Field Φ₀]
    [Algebra Φ₀ (dualStdModelField K i)]
    (hΦ : (algebraMap Φ₀ (dualStdModelField K i)).fieldRange = Subfield.closure (Set.range (u K i))) :
    LinearIndependent Φ₀ fun k => embK K i (B k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StandardModelDualRank».«linIndep» := P2M_GroundTheory_Heights__Heights_StandardModelDualRank_linIndep_05cf3734c663
