-- Prove2me | Theorems.hex_86.hex_8f.Thm_GroundTheory_ProfCoh_funTensorEquiv_tprod
-- name    : GroundTheory.ProfCoh.funTensorEquiv_tprod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:48:23.627784+00:00
-- url     : https://prove2.me/theorems/868faa57-6597-5742-9916-dd6a308f831b
-- title:
--   Prof Coh: fun Tensor Equiv tprod
-- statement:
--   The Prof Coh construction uses the fun Tensor Equiv tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L209-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L209-L218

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

theorem GroundTheory.ProfCoh.funTensorEquiv_tprod (g : Γ) (t : (X → k) ⊗[k] N) (x : X) :
    funTensorEquiv (((GroundTheory.Global.funPermRep k Γ X).tprod σ) g t) x =
      σ g (funTensorEquiv t (g⁻¹ • x)) := by sorry
