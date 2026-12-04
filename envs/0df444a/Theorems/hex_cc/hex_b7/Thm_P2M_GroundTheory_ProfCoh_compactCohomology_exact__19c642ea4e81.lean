-- Prove2me | Theorems.hex_cc.hex_b7.Thm_P2M_GroundTheory_ProfCoh_compactCohomology_exact__19c642ea4e81
-- name    : P2M_GroundTheory_ProfCoh_compactCohomology_exact__19c642ea4e81
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:15.143135+00:00
-- url     : https://prove2.me/theorems/ccb7a340-fb50-553f-88b7-da83bd7d22e6
-- title:
--   P2 M Ground Theory Prof Coh compact Cohomology exact  19c642ea4e81: P2 M Ground Theory Prof Coh compact Cohomology exact  19c642ea4e81
-- statement:
--   The P2 M Ground Theory Prof Coh compact Cohomology exact  19c642ea4e81 construction uses the P2 M Ground Theory Prof Coh compact Cohomology exact  19c642ea4e81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology.lean#L322-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology.lean#L322-L326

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

theorem P2M_GroundTheory_ProfCoh_compactCohomology_exact__19c642ea4e81 (n : ℕ) :
    (ShortComplex.mk (compactCohomologyMap φ S.g (fun v => (Sᵥ v).g) (fun v => (s v).comm₂₃) n)
      (compactδ φ s hS hSᵥ n)
      ((compactCochains_shortExact φ s hS hSᵥ).comp_δ n (n + 1) rfl)).Exact := by sorry

alias «GroundTheory».«ProfCoh».«compactCohomology_exact₃» := P2M_GroundTheory_ProfCoh_compactCohomology_exact__19c642ea4e81
