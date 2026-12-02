-- Prove2me | Theorems.hex_a7.hex_96.Thm_GroundTheory_ProfCoh_LeibnizPairing_homologyMap_prodFst_prod_homology
-- name    : GroundTheory.ProfCoh.LeibnizPairing.homologyMap_prodFst_prod_homology
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:48:55.068185+00:00
-- url     : https://prove2.me/theorems/a7961e9b-bbf7-5a09-b237-9114f848e3d8
-- title:
--   Leibniz Pairing: homology Map prod Fst prod homology
-- statement:
--   The Leibniz Pairing construction uses the homology Map prod Fst prod homology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/HomologyMapProdFstProdLeftHomology.lean#L269-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/HomologyMapProdFstProdLeftHomology.lean#L269-L283

import Mathlib
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap
import Definitions.hex_cd.hex_73.Def_GroundTheory_ProfiniteCohomology_RealPlaces_NormHomotopy
import Definitions.hex_f5.hex_67.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeHomotopy
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_88.hex_90.Def_GroundTheory_ProfiniteCohomology_RealPlaces_HomologyMapProdFstProdLeftHomology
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
variable {M₁ M₂ N₁ N₂ P₁ P₂ N : CochainComplex (ModuleCat.{u} k) ℕ}

theorem GroundTheory.ProfCoh.LeibnizPairing.homologyMap_prodFst_prod_homology (μ₁ : LeibnizPairing M₁ N₁ P₁)
    (μ₂ : LeibnizPairing M₂ N₂ P₂) {r s n : ℕ} (h : r + s = n)
    (x : (prodComplex M₁ M₂).homology r) (y : (prodComplex N₁ N₂).homology s) :
    (HomologicalComplex.homologyMap (prodFst P₁ P₂) n).hom ((LeibnizPairing.prod μ₁ μ₂).homology h x y) =
      μ₁.homology h ((HomologicalComplex.homologyMap (prodFst M₁ M₂) r).hom x)
        ((HomologicalComplex.homologyMap (prodFst N₁ N₂) s).hom y) := by sorry
