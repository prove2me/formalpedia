-- Prove2me | Theorems.hex_a2.hex_1e.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft_homology_homology__9333d8f83697
-- name    : P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft_homology_homology__9333d8f83697
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:14.21865+00:00
-- url     : https://prove2.me/theorems/a21ee75b-9c2a-52a2-9820-b741ca255717
-- title:
--   P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left homology homology  9333d8f83697: P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left homology homology  9333d8f83697
-- statement:
--   The P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left homology homology  9333d8f83697 construction uses the P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left homology homology  9333d8f83697 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ConePairing.lean#L125-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ConePairing.lean#L125-L140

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
variable {K L K' L' N N' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'}
  (μL : LeibnizPairing L N' L') (ρ : N ⟶ N') (μK : LeibnizPairing K N K')
  (hc : ∀ {r s n : ℕ} (h : r + s = n) (x : K.X r) (z : N.X s),
    (f'.f n).hom (μK.μ h x z) = μL.μ h ((f.f r).hom x) ((ρ.f s).hom z))

theorem P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft_homology_homology__9333d8f83697 {r s n : ℕ} (h : r + s = n) (h' : r + 1 + s = n + 1)
    (ξ : L.homology r) (z : N.homology s) :
    (coconeLeft μL ρ μK hc).homology h' ((mappingCoconeNat.homologyδ f r).hom ξ) z =
      (mappingCoconeNat.homologyδ f' n).hom
        (μL.homology h ξ ((HomologicalComplex.homologyMap ρ s).hom z)) := by sorry

alias «GroundTheory».«ProfCoh».«LeibnizPairing».«coconeLeft_homology_homologyδ» := P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft_homology_homology__9333d8f83697
