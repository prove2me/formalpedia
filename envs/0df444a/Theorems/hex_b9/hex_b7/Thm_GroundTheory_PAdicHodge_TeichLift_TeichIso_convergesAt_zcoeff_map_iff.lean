-- Prove2me | Theorems.hex_b9.hex_b7.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_convergesAt_zcoeff_map_iff
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichIso.convergesAt_zcoeff_map_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:18:22.124842+00:00
-- url     : https://prove2.me/theorems/b9b72c49-22a4-57bc-a175-42e536675311
-- title:
--   Teich Iso: converges At zcoeff map iff
-- statement:
--   The Teich Iso construction uses the converges At zcoeff map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean#L90-L92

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichIso.convergesAt_zcoeff_map_iff {x : Γ} {ρ : ℝ} :
    ConvergesAt (T.zcoeff (G.ψ x)) ρ ↔ ConvergesAt (T.zcoeff x) ρ := by sorry
