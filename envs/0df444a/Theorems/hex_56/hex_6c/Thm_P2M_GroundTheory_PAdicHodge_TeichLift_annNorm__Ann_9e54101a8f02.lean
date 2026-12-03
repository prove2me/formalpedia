-- Prove2me | Theorems.hex_56.hex_6c.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_annNorm__Ann_9e54101a8f02
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_annNorm__Ann_9e54101a8f02
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:46:07.631155+00:00
-- url     : https://prove2.me/theorems/566cb958-fa05-5543-bb48-4b6a5c8b5c5e
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift ann Norm  Ann 9e54101a8f02: P2 M Ground Theory PAdic Hodge Teich Lift ann Norm  Ann 9e54101a8f02
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift ann Norm  Ann 9e54101a8f02 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift ann Norm  Ann 9e54101a8f02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnnPt.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnnPt.lean#L27-L29

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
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
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
include hξ

theorem P2M_GroundTheory_PAdicHodge_TeichLift_annNorm__Ann_9e54101a8f02 (r : AnnRad ρ0 σ0) :
    T.annNorm ρ0 σ0 r (T.ξAnn ξ) = max (T.ptRad ξ) r := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«annNorm_ξAnn» := P2M_GroundTheory_PAdicHodge_TeichLift_annNorm__Ann_9e54101a8f02
