-- Prove2me | Theorems.hex_cf.hex_b2.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_extMap_extFrob
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichIso.extMap_extFrob
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:18:25.581154+00:00
-- url     : https://prove2.me/theorems/cfb2d55b-3263-5022-ac2f-1c582e768355
-- title:
--   Teich Iso: ext Map ext Frob
-- statement:
--   The Teich Iso construction uses the ext Map ext Frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L307-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L307-L316

import Mathlib
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichIso
variable {T}
variable (G : T.TeichIso)
variable (ρ0 : Set.Ioo (0 : ℝ) 1)
variable {ρ0}
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichIso.extMap_extFrob (h : ∀ x, G.ψ (F.φ x) = F.φ (G.ψ x)) (σ : Set.Ioo (0 : ℝ) 1)
    (x : T.RobbaExt σ) :
    G.extMap (F.powRadius σ) (F.extFrob σ x) = F.extFrob σ (G.extMap σ x) := by sorry
