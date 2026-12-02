-- Prove2me | Theorems.hex_9d.hex_a3.Thm_GroundTheory_ProfCoh_tateCoindIso_hom
-- name    : GroundTheory.ProfCoh.tateCoindIso_hom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T16:48:00.450314+00:00
-- url     : https://prove2.me/theorems/9da3379d-589d-5737-babb-4724488ed26f
-- title:
--   Prof Coh: tate Coind Iso hom
-- statement:
--   The Prof Coh construction uses the tate Coind Iso hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/Induced.lean#L203-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/Induced.lean#L203-L206

import Mathlib
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ProfiniteCohomology_RealPlaces_InducedDropOut
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap
import Definitions.hex_f3.hex_c9.Def_GroundTheory_ProfiniteCohomology_MackeyFormula
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_8b.hex_fc.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_Acyclic
import Definitions.hex_63.hex_85.Def_GroundTheory_ProfiniteCohomology_RealPlaces_Induced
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
  [CompactSpace G] {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] [∀ v, CompactSpace (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
variable (U : OpenSubgroup G) (N : Rep.{u} k (U : Subgroup G)) [IsDiscreteRep N]

theorem GroundTheory.ProfCoh.tateCoindIso_hom (hU : FreeOnCosets ψ (U : Subgroup G)) (n : ℕ) :
    (tateCoindIso φ ψ U N hU n).hom =
      tateForget φ ψ _ _ _ _ _ (n + 1) ≫ (mackeyCompactCohomologyIso U φ N (n + 1)).hom := by sorry
