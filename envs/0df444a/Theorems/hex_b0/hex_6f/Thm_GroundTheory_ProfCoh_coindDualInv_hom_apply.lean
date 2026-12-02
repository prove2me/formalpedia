-- Prove2me | Theorems.hex_b0.hex_6f.Thm_GroundTheory_ProfCoh_coindDualInv_hom_apply
-- name    : GroundTheory.ProfCoh.coindDualInv_hom_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:17:45.529102+00:00
-- url     : https://prove2.me/theorems/b06f3e75-c04a-5d87-a519-fb8f8f6d4b12
-- title:
--   Prof Coh: coind Dual Inv hom apply
-- statement:
--   The Prof Coh construction uses the coind Dual Inv hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/InducedDual.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/InducedDual.lean#L121-L126

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_88.hex_9d.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual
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
open CategoryTheory MonoidalCategory
universe u
variable {k Γ : Type u} [CommRing k] [Group Γ] (W : Subgroup Γ) (V : Type u) [AddCommGroup V]
  [Module k V]
variable (D : Rep.{u} k Γ)

theorem GroundTheory.ProfCoh.coindDualInv_hom_apply (l : Rep.coind W.subtype (Rep.trivial k W V) →ₗ[k] D) (x : Γ)
    (a : V) :
    (((coindDualInv W V D).hom l).1 x : V →ₗ[k] D) a =
      D.ρ x (l ((Rep.coind W.subtype (Rep.trivial k W V)).ρ x⁻¹
        ((coindSingle (k := k) W V).hom a))) := by sorry
