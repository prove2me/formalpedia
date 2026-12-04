-- Prove2me | Theorems.hex_7e.hex_e7.Thm_P2M_GroundTheory_ProfCoh_compactRes_exact__7ed8b9600ea3
-- name    : P2M_GroundTheory_ProfCoh_compactRes_exact__7ed8b9600ea3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:46:15.228626+00:00
-- url     : https://prove2.me/theorems/7ee79bce-65f8-5654-82fb-f678a671462f
-- title:
--   P2 M Ground Theory Prof Coh compact Res exact  7ed8b9600ea3: P2 M Ground Theory Prof Coh compact Res exact  7ed8b9600ea3
-- statement:
--   The P2 M Ground Theory Prof Coh compact Res exact  7ed8b9600ea3 construction uses the P2 M Ground Theory Prof Coh compact Res exact  7ed8b9600ea3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Devissage.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Devissage.lean#L56-L62

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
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
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
  {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃]
variable (hS : S.ShortExact)

theorem P2M_GroundTheory_ProfCoh_compactRes_exact__7ed8b9600ea3 (n : ℕ) :
    (ShortComplex.mk (compactCohomologyResMap φ S.g n) (compactδRes φ hS n)
      ((compactCochains_shortExact φ (Sᵥ := fun v => S.map (Rep.resFunctor (φ v).toMonoidHom))
        (fun _ => 𝟙 _) hS (fun v => (Rep.shortExact_res (φ v).toMonoidHom).2 hS)).comp_δ n
          (n + 1) rfl)).Exact := by sorry

alias «GroundTheory».«ProfCoh».«compactRes_exact₃» := P2M_GroundTheory_ProfCoh_compactRes_exact__7ed8b9600ea3
