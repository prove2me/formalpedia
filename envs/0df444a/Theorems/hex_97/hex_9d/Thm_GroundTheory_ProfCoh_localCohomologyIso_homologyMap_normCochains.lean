-- Prove2me | Theorems.hex_97.hex_9d.Thm_GroundTheory_ProfCoh_localCohomologyIso_homologyMap_normCochains
-- name    : GroundTheory.ProfCoh.localCohomologyIso_homologyMap_normCochains
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:18:08.349577+00:00
-- url     : https://prove2.me/theorems/979d5d16-a68c-5933-8738-87b67430ea89
-- title:
--   Prof Coh: local Cohomology Iso homology Map norm Cochains
-- statement:
--   The Prof Coh construction uses the local Cohomology Iso homology Map norm Cochains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/LocalCohomologyIsoHomologyMapNormCochains.lean#L325-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/LocalCohomologyIsoHomologyMapNormCochains.lean#L325-L341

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

theorem GroundTheory.ProfCoh.localCohomologyIso_homologyMap_normCochains
    (y : (degZeroComplex (ModuleCat.of k (∀ w, Aᵣ w))).homology 0) :
    (localCohomologyIso Aᵣ 0).hom.hom ((HomologicalComplex.homologyMap (normCochains Aᵣ) 0).hom y) =
      fun w => normClass (Aᵣ w)
        ((show ∀ w, Aᵣ w from (degZeroHomologyIso (ModuleCat.of k (∀ w, Aᵣ w))).hom.hom y) w) := by sorry
