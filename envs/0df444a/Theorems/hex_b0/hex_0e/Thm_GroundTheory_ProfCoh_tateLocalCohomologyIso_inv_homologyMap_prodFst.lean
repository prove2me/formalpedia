-- Prove2me | Theorems.hex_b0.hex_0e.Thm_GroundTheory_ProfCoh_tateLocalCohomologyIso_inv_homologyMap_prodFst
-- name    : GroundTheory.ProfCoh.tateLocalCohomologyIso_inv_homologyMap_prodFst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:24:55.085323+00:00
-- url     : https://prove2.me/theorems/b00ed566-ab00-5a18-bc99-84e39feb868d
-- title:
--   Prof Coh: tate Local Cohomology Iso inv homology Map prod Fst
-- statement:
--   The Prof Coh construction uses the tate Local Cohomology Iso inv homology Map prod Fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/InducedDefs.lean#L41-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/InducedDefs.lean#L41-L52

import Mathlib
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
import Definitions.hex_3c.hex_52.Def_GroundTheory_ProfiniteCohomology_RealPlaces_InducedDefs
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
  (A : Rep.{u} k G) [IsDiscreteRep A] (Aᵥ : ∀ v, Rep.{u} k (H v))
  [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
  (Aᵣ : ∀ w, Rep.{u} k (F w)) [∀ w, IsDiscreteRep (Aᵣ w)]
  (ar : ∀ w, Rep.res (ψ w).toMonoidHom A ⟶ Aᵣ w)
omit [∀ w, Fintype (F w)]

theorem GroundTheory.ProfCoh.tateLocalCohomologyIso_inv_homologyMap_prodFst (n : ℕ) :
    (tateLocalCohomologyIso Aᵥ Aᵣ n).inv ≫ HomologicalComplex.homologyMap (prodFst _ _) n =
      tateLocalFst Aᵥ Aᵣ n ≫ (localCohomologyIso Aᵥ n).inv := by sorry
