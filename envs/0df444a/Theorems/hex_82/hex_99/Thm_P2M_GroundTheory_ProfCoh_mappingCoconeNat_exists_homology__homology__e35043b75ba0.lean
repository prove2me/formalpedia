-- Prove2me | Theorems.hex_82.hex_99.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_exists_homology__homology__e35043b75ba0
-- name    : P2M_GroundTheory_ProfCoh_mappingCoconeNat_exists_homology__homology__e35043b75ba0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:32.834715+00:00
-- url     : https://prove2.me/theorems/8299fc0c-75bf-53f0-9a46-728c01846824
-- title:
--   P2 M Ground Theory Prof Coh mapping Cocone Nat exists homology  homology  e35043b75ba0: P2 M Ground Theory Prof Coh mapping Cocone Nat exists homology  homology  e35043b75ba0
-- statement:
--   The P2 M Ground Theory Prof Coh mapping Cocone Nat exists homology  homology  e35043b75ba0 construction uses the P2 M Ground Theory Prof Coh mapping Cocone Nat exists homology  homology  e35043b75ba0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ConePairing.lean#L100-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ConePairing.lean#L100-L116

import Mathlib
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_b0.hex_6e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ShiftNegOneHomologyIsoSymmHom
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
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
open GroundTheory.ProfCoh.LeibnizPairing

theorem P2M_GroundTheory_ProfCoh_mappingCoconeNat_exists_homology__homology__e35043b75ba0
    {K L : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L) (r : ℕ) (c : L.cycles r) :
    ∃ c' : (mappingCoconeNat f).cycles (r + 1),
      (mappingCoconeNat.homologyδ f r).hom ((L.homologyπ r).hom c) =
        ((mappingCoconeNat f).homologyπ (r + 1)).hom c' ∧
      ((mappingCoconeNat f).iCycles (r + 1)).hom c' =
        (((0 : K.X (r + 1)), shiftNegOneSucc L r ((L.iCycles r).hom c)) :
          K.X (r + 1) × shiftNegOneX L (r + 1)) := by sorry

alias «GroundTheory».«ProfCoh».«mappingCoconeNat».«exists_homologyδ_homologyπ» := P2M_GroundTheory_ProfCoh_mappingCoconeNat_exists_homology__homology__e35043b75ba0
