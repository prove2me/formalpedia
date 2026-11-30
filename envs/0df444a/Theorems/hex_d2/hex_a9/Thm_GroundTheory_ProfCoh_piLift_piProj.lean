-- Prove2me | Theorems.hex_d2.hex_a9.Thm_GroundTheory_ProfCoh_piLift_piProj
-- name    : GroundTheory.ProfCoh.piLift_piProj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:51:31.918137+00:00
-- url     : https://prove2.me/theorems/d2a9cf13-0d7e-544c-a8b0-e5981da706f0
-- title:
--   Prof Coh: pi Lift pi Proj
-- statement:
--   The Prof Coh construction uses the pi Lift pi Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/HomologyMapPiLiftPiHomologyIsoHom.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/HomologyMapPiLiftPiHomologyIsoHom.lean#L35-L37

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
variable {ι : Type u} (K : ι → CochainComplex (ModuleCat.{u} k) ℕ)

theorem GroundTheory.ProfCoh.piLift_piProj {M : CochainComplex (ModuleCat.{u} k) ℕ} (g : ∀ v, M ⟶ K v) (v : ι) :
    piLift g ≫ piProj K v = g v := by sorry
