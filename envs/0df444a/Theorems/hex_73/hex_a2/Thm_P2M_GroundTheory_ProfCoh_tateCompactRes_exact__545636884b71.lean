-- Prove2me | Theorems.hex_73.hex_a2.Thm_P2M_GroundTheory_ProfCoh_tateCompactRes_exact__545636884b71
-- name    : P2M_GroundTheory_ProfCoh_tateCompactRes_exact__545636884b71
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:20.27666+00:00
-- url     : https://prove2.me/theorems/73a2870d-9aaa-5a24-81e8-29d94118c987
-- title:
--   P2 M Ground Theory Prof Coh tate Compact Res exact  545636884b71: P2 M Ground Theory Prof Coh tate Compact Res exact  545636884b71
-- statement:
--   The P2 M Ground Theory Prof Coh tate Compact Res exact  545636884b71 construction uses the P2 M Ground Theory Prof Coh tate Compact Res exact  545636884b71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/DevissageDefs.lean#L184-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/DevissageDefs.lean#L184-L190

import Mathlib
import Definitions.hex_76.hex_22.Def_GroundTheory_ProfiniteCohomology_RealPlaces_CupSequence
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_2f.hex_e3.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageDefs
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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
  {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃]
variable (hS : S.ShortExact)
include hS

theorem P2M_GroundTheory_ProfCoh_tateCompactRes_exact__545636884b71 (n : ℕ) :
    (ShortComplex.mk (tateCompactCohomologyResMap φ ψ S.f n) (tateCompactCohomologyResMap φ ψ S.g n)
      (by rw [← tateCompactCohomologyResMap_comp, S.zero, tateCompactCohomologyResMap_zero])).Exact := by sorry

alias «GroundTheory».«ProfCoh».«tateCompactRes_exact₂» := P2M_GroundTheory_ProfCoh_tateCompactRes_exact__545636884b71
