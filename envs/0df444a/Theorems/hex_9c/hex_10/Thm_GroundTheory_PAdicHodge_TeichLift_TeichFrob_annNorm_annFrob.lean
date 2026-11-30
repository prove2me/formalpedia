-- Prove2me | Theorems.hex_9c.hex_10.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_annNorm_annFrob
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.annNorm_annFrob
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:20:08.170158+00:00
-- url     : https://prove2.me/theorems/9c108132-e3a0-53b5-a188-528b0854078d
-- title:
--   Teich Frob: ann Norm ann Frob
-- statement:
--   The Teich Frob construction uses the ann Norm ann Frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L459-L463
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L459-L463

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
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.annNorm_annFrob (r : AnnRad ρ0 σ0) (x : T.Ann ρ0 σ0) :
    T.annNorm _ _ (F.annPowRad r) (F.annFrob x) = T.annNorm ρ0 σ0 r x ^ p ^ F.a := by sorry
