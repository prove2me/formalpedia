-- Prove2me | Theorems.hex_a3.hex_fe.Thm_GroundTheory_ProfCoh_mappingCoconeNat_homologyMap_mapOfHomotopy_coconeLeft
-- name    : GroundTheory.ProfCoh.mappingCoconeNat.homologyMap_mapOfHomotopy_coconeLeft
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:45.653398+00:00
-- url     : https://prove2.me/theorems/a3fe3134-9e0d-5b5e-b06e-84bf8c544336
-- title:
--   mapping Cocone Nat: homology Map map Of Homotopy cocone Left
-- statement:
--   The mapping Cocone Nat construction uses the homology Map map Of Homotopy cocone Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConeProduct.lean#L110-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConeProduct.lean#L110-L210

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

theorem GroundTheory.ProfCoh.mappingCoconeNat.homologyMap_mapOfHomotopy_coconeLeft
    (hc : ∀ {r s n : ℕ} (h : r + s = n) (x : KA.X r) (z : N.X s),
      (fC.f n).hom (μK.μ h x z) = μL.μ h ((fA.f r).hom x) ((ρ.f s).hom z))
    (hc' : ∀ {r s n : ℕ} (h : r + s = n) (x : KA'.X r) (z : N'.X s),
      (fC'.f n).hom (μK'.μ h x z) = μL'.μ h ((fA'.f r).hom x) ((ρ'.f s).hom z))
    (hα : ∀ {r s n : ℕ} (h : r + s = n) (x : KA.X r) (z : N.X s),
      (αC.f n).hom (μK.μ h x z) = μK'.μ h ((αA.f r).hom x) ((αN.f s).hom z))
    (hβ : ∀ {r s n : ℕ} (h : r + s = n) (y : LA.X r) (w : LN.X s),
      (βC.f n).hom (μL.μ h y w) = μL'.μ h ((βA.f r).hom y) ((βN.f s).hom w))
    (hh : ∀ {r s m : ℕ} (h : r + 1 + (s + 1) = m + 1) (x : KA.X (r + 1)) (z : N.X (s + 1)),
      (hC.hom (m + 1) m).hom (μK.μ h x z) =
        μL'.μ (show r + (s + 1) = m by omega) ((hA.hom (r + 1) r).hom x)
            ((ρ'.f (s + 1)).hom ((αN.f (s + 1)).hom z)) +
          (-1 : k) ^ (r + 1) • μL'.μ (show r + 1 + s = m by omega)
            ((βA.f (r + 1)).hom ((fA.f (r + 1)).hom x)) ((hN.hom (s + 1) s).hom z))
    (hh₀ : ∀ {s m : ℕ} (h : 0 + (s + 1) = m + 1) (x : KA.X 0) (z : N.X (s + 1)),
      (hC.hom (m + 1) m).hom (μK.μ h x z) =
        μL'.μ (show 0 + s = m by omega) ((βA.f 0).hom ((fA.f 0).hom x)) ((hN.hom (s + 1) s).hom z))
    (hh₁ : ∀ {r m : ℕ} (h : r + 1 + 0 = m + 1) (x : KA.X (r + 1)) (z : N.X 0),
      (hC.hom (m + 1) m).hom (μK.μ h x z) =
        μL'.μ (show r + 0 = m by omega) ((hA.hom (r + 1) r).hom x)
          ((ρ'.f 0).hom ((αN.f 0).hom z)))
    {r s n : ℕ} (h : r + s = n) (x : (mappingCoconeNat fA).homology r) (z : N.homology s) :
    (HomologicalComplex.homologyMap (mapOfHomotopy hC) n).hom
        ((LeibnizPairing.coconeLeft μL ρ μK hc).homology h x z) =
      (LeibnizPairing.coconeLeft μL' ρ' μK' hc').homology h
        ((HomologicalComplex.homologyMap (mapOfHomotopy hA) r).hom x)
        ((HomologicalComplex.homologyMap αN s).hom z) := by sorry
