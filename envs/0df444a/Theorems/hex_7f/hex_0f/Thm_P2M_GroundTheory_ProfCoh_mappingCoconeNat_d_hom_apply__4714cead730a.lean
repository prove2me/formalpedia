-- Prove2me | Theorems.hex_7f.hex_0f.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_d_hom_apply__4714cead730a
-- name    : P2M_GroundTheory_ProfCoh_mappingCoconeNat_d_hom_apply__4714cead730a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:13:38.557232+00:00
-- url     : https://prove2.me/theorems/7f0f4b13-7b00-5966-9376-a332cf665e84
-- title:
--   P2 M Ground Theory Prof Coh mapping Cocone Nat d hom apply  4714cead730a: P2 M Ground Theory Prof Coh mapping Cocone Nat d hom apply  4714cead730a
-- statement:
--   The P2 M Ground Theory Prof Coh mapping Cocone Nat d hom apply  4714cead730a construction uses the P2 M Ground Theory Prof Coh mapping Cocone Nat d hom apply  4714cead730a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseCupCone.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseCupCone.lean#L19-L25

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_55.hex_3b.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseCupCone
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
open CategoryTheory Limits MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k : Type u} [CommRing k] {K L K' L' N N' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L}
  {f' : K' ⟶ L'} (μL : LeibnizPairing L N' L') (ρ : N ⟶ N') (μK : LeibnizPairing K N K')
  (hc : ∀ {r s n : ℕ} (h : r + s = n) (x : K.X r) (z : N.X s),
    (f'.f n).hom (μK.μ h x z) = μL.μ h ((f.f r).hom x) ((ρ.f s).hom z))
omit [CommRing k]

theorem P2M_GroundTheory_ProfCoh_mappingCoconeNat_d_hom_apply__4714cead730a {k : Type u} [CommRing k] {K L : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L)
    (n : ℕ) (x : K.X n) (y : shiftNegOneX L n) :
    ((mappingCoconeNat f).d n (n + 1)).hom ((x, y) : K.X n × shiftNegOneX L n) =
      (((K.d n (n + 1)).hom x, shiftNegOneSucc L n ((f.f n).hom x) + (shiftNegOneD L n).hom y) :
        K.X (n + 1) × shiftNegOneX L (n + 1)) := by sorry

alias «GroundTheory».«ProfCoh».«mappingCoconeNat_d_hom_apply'» := P2M_GroundTheory_ProfCoh_mappingCoconeNat_d_hom_apply__4714cead730a
