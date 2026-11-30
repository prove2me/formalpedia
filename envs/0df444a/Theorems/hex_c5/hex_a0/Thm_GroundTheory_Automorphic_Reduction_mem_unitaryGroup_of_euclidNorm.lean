-- Prove2me | Theorems.hex_c5.hex_a0.Thm_GroundTheory_Automorphic_Reduction_mem_unitaryGroup_of_euclidNorm
-- name    : GroundTheory.Automorphic.Reduction.mem_unitaryGroup_of_euclidNorm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:59:32.777071+00:00
-- url     : https://prove2.me/theorems/c5a0f337-4b63-55aa-8afd-47a66943b87f
-- title:
--   Reduction: mem unitary Group of euclid Norm
-- statement:
--   The Reduction construction uses the mem unitary Group of euclid Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolume.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolume.lean#L20-L39

import Mathlib
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_c1.hex_09.Def_GroundTheory_AutomorphicForms_RestrictedProductMatrix
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Set Matrix NumberField
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.mem_unitaryGroup_of_euclidNorm {M : Matrix (Fin n) (Fin n) 𝕜}
    (hM : ∀ y : Fin n → 𝕜, euclidNorm (y ᵥ* M) = euclidNorm y) : M ∈ unitaryGroup (Fin n) 𝕜 := by sorry
