-- Prove2me | Theorems.hex_52.hex_97.Thm_GroundTheory_ProfCoh_natCard_fixedBy_sigma
-- name    : GroundTheory.ProfCoh.natCard_fixedBy_sigma
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:22.956389+00:00
-- url     : https://prove2.me/theorems/52973764-3086-56eb-91b7-41d99b464469
-- title:
--   Prof Coh: nat Card fixed By sigma
-- statement:
--   The Prof Coh construction uses the nat Card fixed By sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ToFunEqZeroOfForallIsCyclic.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ToFunEqZeroOfForallIsCyclic.lean#L18-L29

import Mathlib
import Definitions.hex_5d.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Additive
import Definitions.hex_9d.hex_09.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ArtinDefs
import Definitions.hex_f7.hex_5d.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ArtinCount
import Definitions.hex_1e.hex_f7.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_PermLattice
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Definitions.hex_15.hex_1b.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ToFunEqZeroOfForallIsCyclic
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
open MulAction Representation
open scoped TensorProduct
universe u
attribute [local instance] QuotientGroup.subsingleton_quotient_top

theorem GroundTheory.ProfCoh.natCard_fixedBy_sigma {G : Type*} [Group G] {J : Type*} [Fintype J] (Y : J → Type*)
    [∀ j, MulAction G (Y j)] [∀ j, Finite (Y j)] (x : G) :
    Nat.card (fixedBy (Σ j, Y j) x) = ∑ j, Nat.card (fixedBy (Y j) x) := by sorry
