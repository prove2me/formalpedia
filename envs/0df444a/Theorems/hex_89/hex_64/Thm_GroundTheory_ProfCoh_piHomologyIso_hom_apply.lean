-- Prove2me | Theorems.hex_89.hex_64.Thm_GroundTheory_ProfCoh_piHomologyIso_hom_apply
-- name    : GroundTheory.ProfCoh.piHomologyIso_hom_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:17.014408+00:00
-- url     : https://prove2.me/theorems/8964c442-9dd1-5a58-91eb-be411e835ad1
-- title:
--   Prof Coh: pi Homology Iso hom apply
-- statement:
--   The Prof Coh construction uses the pi Homology Iso hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/HomologyMapPiLiftPiHomologyIsoHom.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/HomologyMapPiLiftPiHomologyIsoHom.lean#L84-L86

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

theorem GroundTheory.ProfCoh.piHomologyIso_hom_apply (n : ℕ) (h : (piComplex K).homology n) (v : ι) :
    (piHomologyIso K n).hom.hom h v = (HomologicalComplex.homologyMap (piProj K v) n).hom h := by sorry
