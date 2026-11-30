-- Prove2me | Theorems.hex_7b.hex_5d.Thm_GroundTheory_Automorphic_Reduction_norm_det_unitary
-- name    : GroundTheory.Automorphic.Reduction.norm_det_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:29.322777+00:00
-- url     : https://prove2.me/theorems/7b5d80c7-a8f4-5a5a-86e1-5a78b3249e90
-- title:
--   Reduction: norm det unitary
-- statement:
--   The Reduction construction uses the norm det unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L194-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L194-L201

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]

theorem GroundTheory.Automorphic.Reduction.norm_det_unitary {n : ℕ} (k : unitaryGroup (Fin n) 𝕜) :
    ‖(k : Matrix (Fin n) (Fin n) 𝕜).det‖ = 1 := by sorry
