-- Prove2me | Theorems.hex_af.hex_67.Thm_GroundTheory_ProfCoh_mackeyLocalHomotopy_hom_apply
-- name    : GroundTheory.ProfCoh.mackeyLocalHomotopy_hom_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:10.538046+00:00
-- url     : https://prove2.me/theorems/af679d48-aa37-577f-9977-c78b82653c1d
-- title:
--   Prof Coh: mackey Local Homotopy hom apply
-- statement:
--   The Prof Coh construction uses the mackey Local Homotopy hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L118-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L118-L131

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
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
open CategoryTheory MonoidalCategory TensorProduct GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)]
  [∀ v, TopologicalSpace (Hv v)] [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)]
  (V : OpenSubgroup G) (φ : ∀ v, Hv v →ₜ* G)

theorem GroundTheory.ProfCoh.mackeyLocalHomotopy_hom_apply (N : Rep.{u} k (V : Subgroup G)) [IsDiscreteRep N] (m : ℕ)
    (a : (cochainsComplex (Rep.coind (V : Subgroup G).subtype N)).X (m + 1)) (p : MackeyIndex V φ) :
    ((mackeyLocalHomotopy V φ N).hom (m + 1) m).hom a p =
      -((mackeyCochainsMap V (φ p.1) N p.2.out).f m).hom
        (((cochainsMapAlong (φ p.1).toMonoidHom (continuous_toMonoidHom (φ p.1))
          (𝟙 (Rep.res (φ p.1).toMonoidHom (Rep.coind (V : Subgroup G).subtype N)))).f m).hom
          (conjHomotopyLinear (Rep.coind (V : Subgroup G).subtype N) p.2.out⁻¹ m a)) := by sorry
