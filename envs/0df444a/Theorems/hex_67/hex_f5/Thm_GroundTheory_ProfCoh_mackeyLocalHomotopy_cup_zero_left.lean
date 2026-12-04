-- Prove2me | Theorems.hex_67.hex_f5.Thm_GroundTheory_ProfCoh_mackeyLocalHomotopy_cup_zero_left
-- name    : GroundTheory.ProfCoh.mackeyLocalHomotopy_cup_zero_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:46.017724+00:00
-- url     : https://prove2.me/theorems/67f5aaf0-9f43-58f7-8e4c-874a3022a098
-- title:
--   Prof Coh: mackey Local Homotopy cup zero left
-- statement:
--   The Prof Coh construction uses the mackey Local Homotopy cup zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L386-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L386-L421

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

theorem GroundTheory.ProfCoh.mackeyLocalHomotopy_cup_zero_left {s m : ℕ} (h : 0 + (s + 1) = m + 1)
    (a : (cochainsComplex (Rep.coind (V : Subgroup G).subtype N₁)).X 0)
    (z : (cochainsComplex (Rep.coind (V : Subgroup G).subtype N₂)).X (s + 1)) :
    ((mackeyLocalHomotopy V φ N₃).hom (m + 1) m).hom
        (cupPairingCochains (coindPairing (V : Subgroup G) μ) h a z) =
      (mackeyLocalCup V φ μ).μ (show 0 + s = m by omega)
          (((mackeyLocalMap V φ N₁).f 0).hom
            (((localRes φ (Rep.coind (V : Subgroup G).subtype N₁)
              (fun v => Rep.res (φ v).toMonoidHom (Rep.coind (V : Subgroup G).subtype N₁))
              (fun _ => 𝟙 _)).f 0).hom a))
          (((mackeyLocalHomotopy V φ N₂).hom (s + 1) s).hom z) := by sorry
