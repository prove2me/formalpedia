-- Prove2me | Theorems.hex_7a.hex_79.Thm_P2M_GroundTheory_ProfCoh_degZeroHomologyIso_hom_homology__db28bcdbb21f
-- name    : P2M_GroundTheory_ProfCoh_degZeroHomologyIso_hom_homology__db28bcdbb21f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:18:14.21315+00:00
-- url     : https://prove2.me/theorems/7a79ee76-548b-57b1-8113-8faa1a5a0170
-- title:
--   P2 M Ground Theory Prof Coh deg Zero Homology Iso hom homology  db28bcdbb21f: P2 M Ground Theory Prof Coh deg Zero Homology Iso hom homology  db28bcdbb21f
-- statement:
--   The P2 M Ground Theory Prof Coh deg Zero Homology Iso hom homology  db28bcdbb21f construction uses the P2 M Ground Theory Prof Coh deg Zero Homology Iso hom homology  db28bcdbb21f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/LocalCohomologyIsoHomologyMapNormCochains.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/LocalCohomologyIsoHomologyMapNormCochains.lean#L96-L103

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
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
variable {k : Type u} [CommRing k] (E : ModuleCat.{u} k)

theorem P2M_GroundTheory_ProfCoh_degZeroHomologyIso_hom_homology__db28bcdbb21f (c : (degZeroComplex E).cycles 0) :
    (degZeroHomologyIso E).hom.hom (((degZeroComplex E).homologyπ 0).hom c) =
      ((degZeroComplex E).iCycles 0).hom c := by sorry

alias «GroundTheory».«ProfCoh».«degZeroHomologyIso_hom_homologyπ» := P2M_GroundTheory_ProfCoh_degZeroHomologyIso_hom_homology__db28bcdbb21f
