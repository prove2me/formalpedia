-- Prove2me | Theorems.hex_55.hex_be.Thm_GroundTheory_ProfCoh_mappingCoconeNat_snd_sub_eq_neg_d
-- name    : GroundTheory.ProfCoh.mappingCoconeNat.snd_sub_eq_neg_d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:45.487387+00:00
-- url     : https://prove2.me/theorems/55be717d-c702-547d-8c8a-4048a190cfb8
-- title:
--   mapping Cocone Nat: snd sub eq neg d
-- statement:
--   The mapping Cocone Nat construction uses the snd sub eq neg d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConeProduct.lean#L76-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConeProduct.lean#L76-L100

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

theorem GroundTheory.ProfCoh.mappingCoconeNat.snd_sub_eq_neg_d (hβ : ∀ {r s n : ℕ} (h : r + s = n) (y : LA.X r) (w : LN.X s),
      (βC.f n).hom (μL.μ h y w) = μL'.μ h ((βA.f r).hom y) ((βN.f s).hom w))
    (hh : ∀ {r s m : ℕ} (h : r + 1 + (s + 1) = m + 1) (x : KA.X (r + 1)) (z : N.X (s + 1)),
      (hC.hom (m + 1) m).hom (μK.μ h x z) =
        μL'.μ (show r + (s + 1) = m by omega) ((hA.hom (r + 1) r).hom x)
            ((ρ'.f (s + 1)).hom ((αN.f (s + 1)).hom z)) +
          (-1 : k) ^ (r + 1) • μL'.μ (show r + 1 + s = m by omega)
            ((βA.f (r + 1)).hom ((fA.f (r + 1)).hom x)) ((hN.hom (s + 1) s).hom z))
    (j l : ℕ) (h : j + 1 + (l + 1) = j + l + 1 + 1) (a : KA.X (j + 1)) (b : LA.X j)
    (z : N.X (l + 1)) (hab : (fA.f (j + 1)).hom a = (LA.d j (j + 1)).hom b)
    (hz : (N.d (l + 1) (l + 1 + 1)).hom z = 0) :
    (βC.f (j + l + 1)).hom (μL.μ (show j + (l + 1) = j + l + 1 by omega) b ((ρ.f (l + 1)).hom z)) -
        (hC.hom (j + l + 1 + 1) (j + l + 1)).hom (μK.μ h a z) -
        μL'.μ (show j + (l + 1) = j + l + 1 by omega)
          ((βA.f j).hom b - (hA.hom (j + 1) j).hom a) ((ρ'.f (l + 1)).hom ((αN.f (l + 1)).hom z)) =
      -(LC'.d (j + l) (j + l + 1)).hom ((-1 : k) ^ (j + 1) •
        μL'.μ (show j + l = j + l from rfl) ((βA.f j).hom b) ((hN.hom (l + 1) l).hom z)) := by sorry
