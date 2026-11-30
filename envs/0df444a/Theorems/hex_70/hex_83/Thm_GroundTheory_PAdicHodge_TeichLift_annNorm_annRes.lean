-- Prove2me | Theorems.hex_70.hex_83.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_annRes
-- name    : GroundTheory.PAdicHodge.TeichLift.annNorm_annRes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:20:07.424152+00:00
-- url     : https://prove2.me/theorems/7083239f-a78a-588d-91f2-a9a2f1960d9d
-- title:
--   Teich Lift: ann Norm ann Res
-- statement:
--   The Teich Lift construction uses the ann Norm ann Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L385-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L385-L389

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
variable {ρ1 : Set.Ioo (0 : ℝ) 1} (σ1 : Set.Ioc (0 : ℝ) ρ1) (h : (ρ1 : ℝ) ≤ ρ0)
variable {σ1} (hσ : (σ0 : ℝ) ≤ σ1)

theorem GroundTheory.PAdicHodge.TeichLift.annNorm_annRes (r : AnnRad ρ1 σ1) (x : T.Ann ρ0 σ0) :
    T.annNorm ρ1 σ1 r (T.annRes h hσ x) = T.annNorm ρ0 σ0 (annRadOf h hσ r) x := by sorry
