-- Prove2me | Theorems.hex_79.hex_af.Thm_GroundTheory_ProfCoh_mappingCoconeNat_homotopy_apply_succ_of_d_eq_zero
-- name    : GroundTheory.ProfCoh.mappingCoconeNat.homotopy_apply_succ_of_d_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:47.358595+00:00
-- url     : https://prove2.me/theorems/79af34a2-9c71-5674-a3f5-56a8fc23182c
-- title:
--   mapping Cocone Nat: homotopy apply succ of d eq zero
-- statement:
--   The mapping Cocone Nat construction uses the homotopy apply succ of d eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConeProduct.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConeProduct.lean#L65-L74

import Mathlib
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {KA LA KC LC N LN KA' LA' KC' LC' N' LN' : CochainComplex (ModuleCat.{u} k) ℕ}
  {fA : KA ⟶ LA} {fC : KC ⟶ LC} {ρ : N ⟶ LN}
  {fA' : KA' ⟶ LA'} {fC' : KC' ⟶ LC'} {ρ' : N' ⟶ LN'}
  {αA : KA ⟶ KA'} {βA : LA ⟶ LA'} {αC : KC ⟶ KC'} {βC : LC ⟶ LC'} {αN : N ⟶ N'}
  {βN : LN ⟶ LN'}
  (hA : Homotopy (fA ≫ βA) (αA ≫ fA')) (hC : Homotopy (fC ≫ βC) (αC ≫ fC'))
  (hN : Homotopy (ρ ≫ βN) (αN ≫ ρ'))
  (μL : LeibnizPairing LA LN LC) (μK : LeibnizPairing KA N KC)
  (μL' : LeibnizPairing LA' LN' LC') (μK' : LeibnizPairing KA' N' KC')

theorem GroundTheory.ProfCoh.mappingCoconeNat.homotopy_apply_succ_of_d_eq_zero (l : ℕ) (z : N.X (l + 1))
    (hz : (N.d (l + 1) (l + 1 + 1)).hom z = 0) :
    (βN.f (l + 1)).hom ((ρ.f (l + 1)).hom z) =
      (LN'.d l (l + 1)).hom ((hN.hom (l + 1) l).hom z) + (ρ'.f (l + 1)).hom ((αN.f (l + 1)).hom z) := by sorry
