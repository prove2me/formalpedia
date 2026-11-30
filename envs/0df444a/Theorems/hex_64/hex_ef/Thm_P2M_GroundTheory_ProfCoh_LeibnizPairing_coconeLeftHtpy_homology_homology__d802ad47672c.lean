-- Prove2me | Theorems.hex_64.hex_ef.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeftHtpy_homology_homology__d802ad47672c
-- name    : P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeftHtpy_homology_homology__d802ad47672c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:34:04.501316+00:00
-- url     : https://prove2.me/theorems/64ef6d44-6869-5362-bc42-1a56c6a7f406
-- title:
--   P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left Htpy homology homology  d802ad47672c: P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left Htpy homology homology  d802ad47672c
-- statement:
--   The P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left Htpy homology homology  d802ad47672c construction uses the P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left Htpy homology homology  d802ad47672c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeHomotopy.lean#L155-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeHomotopy.lean#L155-L173

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_f5.hex_67.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeHomotopy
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
  (η : ∀ {r s n : ℕ}, r + s = n → K.X r →ₗ[k] N.X s →ₗ[k] shiftNegOneX L' n)
variable (hη : ∀ {r s n : ℕ} (h : r + s = n) (x : K.X r) (z : N.X s),
  shiftNegOneSucc L' n ((f'.f n).hom (μK.μ h x z)) + (shiftNegOneD L' n).hom (η h x z) =
    shiftNegOneSucc L' n (μL.μ h ((f.f r).hom x) ((ρ.f s).hom z)) +
      η (by omega) ((K.d r (r + 1)).hom x) z +
      (-1 : k) ^ r • η (by omega) x ((N.d s (s + 1)).hom z))

theorem P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeftHtpy_homology_homology__d802ad47672c {r s n : ℕ} (h : r + s = n) (h' : r + 1 + s = n + 1)
    (ξ : L.homology r) (z : N.homology s) :
    (coconeLeftHtpy μL ρ μK η hη).homology h' ((mappingCoconeNat.homologyδ f r).hom ξ) z =
      (mappingCoconeNat.homologyδ f' n).hom
        (μL.homology h ξ ((HomologicalComplex.homologyMap ρ s).hom z)) := by sorry

alias «GroundTheory».«ProfCoh».«LeibnizPairing».«coconeLeftHtpy_homology_homologyδ» := P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeftHtpy_homology_homology__d802ad47672c
