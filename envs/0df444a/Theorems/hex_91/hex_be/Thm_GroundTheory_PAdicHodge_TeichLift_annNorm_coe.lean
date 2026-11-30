-- Prove2me | Theorems.hex_91.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_coe
-- name    : GroundTheory.PAdicHodge.TeichLift.annNorm_coe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:19:54.906749+00:00
-- url     : https://prove2.me/theorems/91beb49b-664d-51f5-8e0a-a4d5aab5bb57
-- title:
--   Teich Lift: ann Norm coe
-- statement:
--   The Teich Lift construction uses the ann Norm coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L158-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L158-L160

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace Uniformity
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0)
variable {ρ0 σ0}

theorem GroundTheory.PAdicHodge.TeichLift.annNorm_coe (r : AnnRad ρ0 σ0) (b : T.AnnCore ρ0 σ0) :
    T.annNorm ρ0 σ0 r (b : T.Ann ρ0 σ0) = gaussNorm (T.coeffB (T.coreVal ρ0 σ0 b)) r := by sorry
