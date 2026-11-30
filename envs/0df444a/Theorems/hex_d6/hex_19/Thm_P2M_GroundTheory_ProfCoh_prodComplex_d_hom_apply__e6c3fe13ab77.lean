-- Prove2me | Theorems.hex_d6.hex_19.Thm_P2M_GroundTheory_ProfCoh_prodComplex_d_hom_apply__e6c3fe13ab77
-- name    : P2M_GroundTheory_ProfCoh_prodComplex_d_hom_apply__e6c3fe13ab77
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:52:18.007679+00:00
-- url     : https://prove2.me/theorems/d619ae82-89aa-5986-9fca-565987cdff00
-- title:
--   P2 M Ground Theory Prof Coh prod Complex d hom apply  e6c3fe13ab77: P2 M Ground Theory Prof Coh prod Complex d hom apply  e6c3fe13ab77
-- statement:
--   The P2 M Ground Theory Prof Coh prod Complex d hom apply  e6c3fe13ab77 construction uses the P2 M Ground Theory Prof Coh prod Complex d hom apply  e6c3fe13ab77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeDefs.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeDefs.lean#L39-L46

import Mathlib
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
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
variable (M N : CochainComplex (ModuleCat.{u} k) ℕ)

theorem P2M_GroundTheory_ProfCoh_prodComplex_d_hom_apply__e6c3fe13ab77 (i j : ℕ) (x : (prodComplex M N).X i) :
    ((prodComplex M N).d i j).hom x =
      (((M.d i j).hom x.1, (N.d i j).hom x.2) : M.X j × N.X j) := by sorry

alias «GroundTheory».«ProfCoh».«prodComplex_d_hom_apply'» := P2M_GroundTheory_ProfCoh_prodComplex_d_hom_apply__e6c3fe13ab77
