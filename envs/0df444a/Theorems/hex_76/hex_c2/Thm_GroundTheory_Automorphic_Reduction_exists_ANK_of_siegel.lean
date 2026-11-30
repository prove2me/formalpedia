-- Prove2me | Theorems.hex_76.hex_c2.Thm_GroundTheory_Automorphic_Reduction_exists_ANK_of_siegel
-- name    : GroundTheory.Automorphic.Reduction.exists_ANK_of_siegel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:51:13.571812+00:00
-- url     : https://prove2.me/theorems/76c244df-76ce-58bf-afd2-c3160235e448
-- title:
--   Reduction: exists ANK of siegel
-- statement:
--   The Reduction construction uses the exists ANK of siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L147-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L147-L190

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
variable {n : ℕ}
variable [MeasurableSpace (GL (Fin n) 𝕜)] [BorelSpace (GL (Fin n) 𝕜)]

theorem GroundTheory.Automorphic.Reduction.exists_ANK_of_siegel {b : GL (Fin n) 𝕜} (hb : (b : Matrix (Fin n) (Fin n) 𝕜).IsUpperTriangular)
    (r : PosDiag (Fin n)) (k₀ : unitaryGroup (Fin n) 𝕜) :
    ∃ (a : diagPosSubgroup (Fin n) 𝕜) (u : upperUnipotentSubgroup (Fin n) 𝕜)
      (k : unitaryGroup (Fin n) 𝕜),
      b * diagPosOf r * Unitary.toUnits k₀ =
        (a : GL (Fin n) 𝕜) * (u : GL (Fin n) 𝕜) * Unitary.toUnits k ∧
      (∀ i, ((a : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) i i =
        ((‖(b : Matrix (Fin n) (Fin n) 𝕜) i i‖ * r.1 i : ℝ) : 𝕜)) ∧
      diagConj a u = unipotentCoordsHomeomorph (unipotentPart (b : Matrix (Fin n) (Fin n) 𝕜)) := by sorry
