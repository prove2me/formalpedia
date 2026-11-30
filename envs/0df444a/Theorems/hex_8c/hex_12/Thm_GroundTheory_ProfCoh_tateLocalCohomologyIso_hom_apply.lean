-- Prove2me | Theorems.hex_8c.hex_12.Thm_GroundTheory_ProfCoh_tateLocalCohomologyIso_hom_apply
-- name    : GroundTheory.ProfCoh.tateLocalCohomologyIso_hom_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:18:04.538211+00:00
-- url     : https://prove2.me/theorems/8c126c72-7c3f-5007-9559-c07f7e328e2c
-- title:
--   Prof Coh: tate Local Cohomology Iso hom apply
-- statement:
--   The Prof Coh construction uses the tate Local Cohomology Iso hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/LocalCohomologyIsoHomologyMapNormCochains.lean#L128-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/LocalCohomologyIsoHomologyMapNormCochains.lean#L128-L132

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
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

theorem GroundTheory.ProfCoh.tateLocalCohomologyIso_hom_apply (n : ℕ) (z : (tateLocalComplex Aᵥ Aᵣ).homology n) :
    (tateLocalCohomologyIso Aᵥ Aᵣ n).hom.hom z =
      ((localCohomologyIso Aᵥ n).hom.hom ((HomologicalComplex.homologyMap (prodFst _ _) n).hom z),
        (localCohomologyIso Aᵣ n).hom.hom ((HomologicalComplex.homologyMap (prodSnd _ _) n).hom z)) := by sorry
