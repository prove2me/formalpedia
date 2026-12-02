-- Prove2me | Theorems.hex_8b.hex_12.Thm_GroundTheory_ProfCoh_finrank_dual_invariants
-- name    : GroundTheory.ProfCoh.finrank_dual_invariants
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:48:23.464944+00:00
-- url     : https://prove2.me/theorems/8b1275a8-d2ba-522f-90cc-1c5a3559bb2f
-- title:
--   Prof Coh: finrank dual invariants
-- statement:
--   The Prof Coh construction uses the finrank dual invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L110-L114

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
variable {k G V : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

theorem GroundTheory.ProfCoh.finrank_dual_invariants [FiniteDimensional k V] (hG : (Fintype.card G : k) ≠ 0) :
    Module.finrank k ρ.dual.invariants = Module.finrank k ρ.invariants := by sorry
