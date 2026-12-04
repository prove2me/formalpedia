-- Prove2me | Theorems.hex_53.hex_6b.Thm_GroundTheory_ProfCoh_coindPairing_cupCochain_comp_apply
-- name    : GroundTheory.ProfCoh.coindPairing_cupCochain_comp_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:31:03.972164+00:00
-- url     : https://prove2.me/theorems/536b9dcc-3a86-55c6-86b5-332ce92b9b5e
-- title:
--   Prof Coh: coind Pairing cup Cochain comp apply
-- statement:
--   The Prof Coh construction uses the coind Pairing cup Cochain comp apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L226-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L226-L236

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
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (V : Subgroup G) {N₁ N₂ N₃ : Rep.{u} k V} (μ : N₁ ⊗ N₂ ⟶ N₃)

theorem GroundTheory.ProfCoh.coindPairing_cupCochain_comp_apply (ι : H →* G) (x : G) {r s n : ℕ} (h : r + s = n)
    (F : (Fin r → G) → Rep.coind V.subtype N₁) (E : (Fin s → G) → Rep.coind V.subtype N₂)
    (σ : Fin n → mackeySubgroup V ι x) :
    ((coindPairing V μ).hom (cupCochain h F E (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ σ))).1 x =
      ((Rep.resFunctor (mackeyConj V ι x)).map μ).hom
        (cupCochain (G := mackeySubgroup V ι x) (A := Rep.res (mackeyConj V ι x) N₁)
          (B := Rep.res (mackeyConj V ι x) N₂) h
          (fun τ => (F (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ τ)).1 x)
          (fun τ => (E (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ τ)).1 x) σ) := by sorry
