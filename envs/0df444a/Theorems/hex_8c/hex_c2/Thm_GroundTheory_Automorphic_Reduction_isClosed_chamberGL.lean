-- Prove2me | Theorems.hex_8c.hex_c2.Thm_GroundTheory_Automorphic_Reduction_isClosed_chamberGL
-- name    : GroundTheory.Automorphic.Reduction.isClosed_chamberGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:29.113035+00:00
-- url     : https://prove2.me/theorems/8cc28b9f-9130-5dee-aee9-052a03a6dae9
-- title:
--   Reduction: is Closed chamber GL
-- statement:
--   The Reduction construction uses the is Closed chamber GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L221-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L221-L266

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
variable {m : ℕ}

theorem GroundTheory.Automorphic.Reduction.isClosed_chamberGL (t : ℝ) : IsClosed (chamberGL (𝕜 := 𝕜) (m := m) t) := by sorry
