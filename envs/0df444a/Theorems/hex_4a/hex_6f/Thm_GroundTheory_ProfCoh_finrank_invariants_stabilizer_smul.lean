-- Prove2me | Theorems.hex_4a.hex_6f.Thm_GroundTheory_ProfCoh_finrank_invariants_stabilizer_smul
-- name    : GroundTheory.ProfCoh.finrank_invariants_stabilizer_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:48:17.732864+00:00
-- url     : https://prove2.me/theorems/4a6f39f3-608c-5b0a-a255-c56c0ce8af14
-- title:
--   Prof Coh: finrank invariants stabilizer smul
-- statement:
--   The Prof Coh construction uses the finrank invariants stabilizer smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L77-L81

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
variable {k G H V W : Type*} [CommRing k] [Group G] [Group H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : Representation k G V)

theorem GroundTheory.ProfCoh.finrank_invariants_stabilizer_smul {X : Type*} [MulAction G X] (g : G) (x : X) :
    Module.finrank k (Representation.invariants (ρ.comp (MulAction.stabilizer G (g • x)).subtype)) =
      Module.finrank k (Representation.invariants (ρ.comp (MulAction.stabilizer G x).subtype)) := by sorry
