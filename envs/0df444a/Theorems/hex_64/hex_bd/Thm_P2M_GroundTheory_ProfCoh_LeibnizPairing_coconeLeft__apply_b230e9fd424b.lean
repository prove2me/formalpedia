-- Prove2me | Theorems.hex_64.hex_bd.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft__apply_b230e9fd424b
-- name    : P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft__apply_b230e9fd424b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:12.671128+00:00
-- url     : https://prove2.me/theorems/64bde636-7f3f-52a8-aef3-d8e79f57a160
-- title:
--   P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left  apply b230e9fd424b: P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left  apply b230e9fd424b
-- statement:
--   The P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left  apply b230e9fd424b construction uses the P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left  apply b230e9fd424b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ConePairing.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ConePairing.lean#L69-L73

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
variable {L N' L' : CochainComplex (ModuleCat.{u} k) ℕ} (μL : LeibnizPairing L N' L')
variable {K K' N : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'} (ρ : N ⟶ N')
  (μK : LeibnizPairing K N K')

theorem P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft__apply_b230e9fd424b {r s n : ℕ} (h : r + s = n) (x : K.X r) (y : shiftNegOneX L r)
    (z : N.X s) :
    coconeLeftμ μL ρ μK (f := f) (f' := f') h ((x, y) : K.X r × shiftNegOneX L r) z =
      ((μK.μ h x z, μL.shiftLeft r s n h y ((ρ.f s).hom z)) : K'.X n × shiftNegOneX L' n) := by sorry

alias «GroundTheory».«ProfCoh».«LeibnizPairing».«coconeLeftμ_apply» := P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft__apply_b230e9fd424b
