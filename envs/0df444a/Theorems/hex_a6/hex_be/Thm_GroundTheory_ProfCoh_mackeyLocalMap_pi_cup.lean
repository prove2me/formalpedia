-- Prove2me | Theorems.hex_a6.hex_be.Thm_GroundTheory_ProfCoh_mackeyLocalMap_pi_cup
-- name    : GroundTheory.ProfCoh.mackeyLocalMap_pi_cup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:25.29248+00:00
-- url     : https://prove2.me/theorems/a6be37ae-2b0e-51e0-9c00-292fc69540a9
-- title:
--   Prof Coh: mackey Local Map pi cup
-- statement:
--   The Prof Coh construction uses the mackey Local Map pi cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L157-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L157-L187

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
variable {N₁ N₂ N₃ : Rep.{u} k (V : Subgroup G)} [IsDiscreteRep N₁] [IsDiscreteRep N₂]
  [IsDiscreteRep N₃] (μ : N₁ ⊗ N₂ ⟶ N₃)

theorem GroundTheory.ProfCoh.mackeyLocalMap_pi_cup {r s n : ℕ} (h : r + s = n)
    (y : (piComplex fun v => cochainsComplex
      (Rep.res (φ v).toMonoidHom (Rep.coind (V : Subgroup G).subtype N₁))).X r)
    (w : (piComplex fun v => cochainsComplex
      (Rep.res (φ v).toMonoidHom (Rep.coind (V : Subgroup G).subtype N₂))).X s) :
    ((mackeyLocalMap V φ N₃).f n).hom ((coindLocalCup V φ μ).μ h y w) =
      (mackeyLocalCup V φ μ).μ h (((mackeyLocalMap V φ N₁).f r).hom y)
        (((mackeyLocalMap V φ N₂).f s).hom w) := by sorry
