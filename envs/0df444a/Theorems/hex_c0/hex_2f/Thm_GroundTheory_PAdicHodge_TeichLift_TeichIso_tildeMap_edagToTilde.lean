-- Prove2me | Theorems.hex_c0.hex_2f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_tildeMap_edagToTilde
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichIso.tildeMap_edagToTilde
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:18:49.979843+00:00
-- url     : https://prove2.me/theorems/c02fa4ba-ba10-578c-8deb-dcddc933a6e5
-- title:
--   Teich Iso: tilde Map edag To Tilde
-- statement:
--   The Teich Iso construction uses the tilde Map edag To Tilde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L272-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L272-L282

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichIso.tildeMap_edagToTilde (b : T.Edag) :
    G.tildeMap (T.edagToTilde b) = T.edagToTilde (G.edagEquiv b) := by sorry
