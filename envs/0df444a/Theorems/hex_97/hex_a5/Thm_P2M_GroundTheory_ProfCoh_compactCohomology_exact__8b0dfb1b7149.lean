-- Prove2me | Theorems.hex_97.hex_a5.Thm_P2M_GroundTheory_ProfCoh_compactCohomology_exact__8b0dfb1b7149
-- name    : P2M_GroundTheory_ProfCoh_compactCohomology_exact__8b0dfb1b7149
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:14.362161+00:00
-- url     : https://prove2.me/theorems/97a52021-efce-520a-bcf1-d579722e4cb5
-- title:
--   P2 M Ground Theory Prof Coh compact Cohomology exact  8b0dfb1b7149: P2 M Ground Theory Prof Coh compact Cohomology exact  8b0dfb1b7149
-- statement:
--   The P2 M Ground Theory Prof Coh compact Cohomology exact  8b0dfb1b7149 construction uses the P2 M Ground Theory Prof Coh compact Cohomology exact  8b0dfb1b7149 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology.lean#L316-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology.lean#L316-L320

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology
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
variable (S : ShortComplex (Rep.{u} k G)) [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] (Sᵥ : ∀ v, ShortComplex (Rep.{u} k (H v))) [∀ v, IsDiscreteRep (Sᵥ v).X₁]
  [∀ v, IsDiscreteRep (Sᵥ v).X₂] [∀ v, IsDiscreteRep (Sᵥ v).X₃]
  (s : ∀ v, S.map (Rep.resFunctor (φ v).toMonoidHom) ⟶ Sᵥ v)
variable {S Sᵥ}
variable (hS : S.ShortExact) (hSᵥ : ∀ v, (Sᵥ v).ShortExact)
include hS hSᵥ

theorem P2M_GroundTheory_ProfCoh_compactCohomology_exact__8b0dfb1b7149 (n : ℕ) :
    (ShortComplex.mk (compactCohomologyMap φ S.f (fun v => (Sᵥ v).f) (fun v => (s v).comm₁₂) n)
      (compactCohomologyMap φ S.g (fun v => (Sᵥ v).g) (fun v => (s v).comm₂₃) n)
      (compactCohomologyMap_f_g φ S Sᵥ s n)).Exact := by sorry

alias «GroundTheory».«ProfCoh».«compactCohomology_exact₂» := P2M_GroundTheory_ProfCoh_compactCohomology_exact__8b0dfb1b7149
