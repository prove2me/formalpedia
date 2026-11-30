-- Prove2me | Theorems.hex_cb.hex_7e.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__4c91b0b7bf6d
-- name    : P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__4c91b0b7bf6d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:05:56.778506+00:00
-- url     : https://prove2.me/theorems/cb7e2f55-8d61-5497-946f-5738feb3bd79
-- title:
--   P2 M Ground Theory Prof Coh mapping Cocone Nat homology exact  4c91b0b7bf6d: P2 M Ground Theory Prof Coh mapping Cocone Nat homology exact  4c91b0b7bf6d
-- statement:
--   The P2 M Ground Theory Prof Coh mapping Cocone Nat homology exact  4c91b0b7bf6d construction uses the P2 M Ground Theory Prof Coh mapping Cocone Nat homology exact  4c91b0b7bf6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ShiftNegOneHomologyIsoSymmHom.lean#L226-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ShiftNegOneHomologyIsoSymmHom.lean#L226-L230

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_b0.hex_6e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ShiftNegOneHomologyIsoSymmHom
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
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L)

theorem P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__4c91b0b7bf6d (n : ℕ) :
    (ShortComplex.mk _ _ (homologyMap_homologyδ f n)).Exact := by sorry

alias «GroundTheory».«ProfCoh».«mappingCoconeNat».«homology_exact₁» := P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__4c91b0b7bf6d
