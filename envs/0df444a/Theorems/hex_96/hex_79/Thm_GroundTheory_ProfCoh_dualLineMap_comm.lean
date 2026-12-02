-- Prove2me | Theorems.hex_96.hex_79.Thm_GroundTheory_ProfCoh_dualLineMap_comm
-- name    : GroundTheory.ProfCoh.dualLineMap_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:48:23.498561+00:00
-- url     : https://prove2.me/theorems/9679295e-3e1a-5171-bd93-8b018866f681
-- title:
--   Prof Coh: dual Line Map comm
-- statement:
--   The Prof Coh construction uses the dual Line Map comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L277-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L277-L286

import Mathlib
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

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
variable {k G : Type u} [Field k] [Group G] (T M : Rep.{u} k G)
variable (hT : Module.finrank k T = 1)

theorem GroundTheory.ProfCoh.dualLineMap_comm (g : G) (f : M →ₗ[k] T) :
    dualLineMap T M hT ((dualRep T M).ρ g f) = (homRep T M).ρ.dual g (dualLineMap T M hT f) := by sorry
