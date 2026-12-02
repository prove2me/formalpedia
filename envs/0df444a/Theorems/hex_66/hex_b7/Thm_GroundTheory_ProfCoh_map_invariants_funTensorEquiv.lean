-- Prove2me | Theorems.hex_66.hex_b7.Thm_GroundTheory_ProfCoh_map_invariants_funTensorEquiv
-- name    : GroundTheory.ProfCoh.map_invariants_funTensorEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:48:23.616337+00:00
-- url     : https://prove2.me/theorems/66b7030e-503c-5c8a-8eb8-5dfd81592832
-- title:
--   Prof Coh: map invariants fun Tensor Equiv
-- statement:
--   The Prof Coh construction uses the map invariants fun Tensor Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L220-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L220-L235

import Mathlib
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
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
open Representation MulAction
open scoped TensorProduct
universe u
noncomputable section
variable {k Γ X N : Type*} [Field k] [Group Γ] [MulAction Γ X] [AddCommGroup N] [Module k N]
  (σ : Representation k Γ N)
variable [Fintype X] [DecidableEq X]

theorem GroundTheory.ProfCoh.map_invariants_funTensorEquiv :
    ((GroundTheory.Global.funPermRep k Γ X).tprod σ).invariants.map
        (funTensorEquiv (k := k) (X := X) (N := N) : (X → k) ⊗[k] N →ₗ[k] (X → N)) =
      equivariantFunctions (X := X) σ := by sorry
