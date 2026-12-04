-- Prove2me | Theorems.hex_60.hex_0d.Thm_GroundTheory_ProfCoh_coindPairing_tmul_apply
-- name    : GroundTheory.ProfCoh.coindPairing_tmul_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:15.698583+00:00
-- url     : https://prove2.me/theorems/600d88d0-7148-593f-846f-b5e05da9e8a5
-- title:
--   Prof Coh: coind Pairing tmul apply
-- statement:
--   The Prof Coh construction uses the coind Pairing tmul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L47-L50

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
variable {k G : Type u} [CommRing k] [Group G] (V : Subgroup G) {N₁ N₂ N₃ : Rep.{u} k V}
  (μ : N₁ ⊗ N₂ ⟶ N₃)

theorem GroundTheory.ProfCoh.coindPairing_tmul_apply (f : Rep.coind V.subtype N₁) (g : Rep.coind V.subtype N₂) (y : G) :
    ((coindPairing V μ).hom (f ⊗ₜ[k] g : (Rep.coind V.subtype N₁ ⊗ Rep.coind V.subtype N₂ :
      Rep k G))).1 y = μ.hom (f.1 y ⊗ₜ[k] g.1 y) := by sorry
