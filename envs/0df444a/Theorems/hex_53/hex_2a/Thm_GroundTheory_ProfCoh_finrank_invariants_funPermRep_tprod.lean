-- Prove2me | Theorems.hex_53.hex_2a.Thm_GroundTheory_ProfCoh_finrank_invariants_funPermRep_tprod
-- name    : GroundTheory.ProfCoh.finrank_invariants_funPermRep_tprod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:48:17.954263+00:00
-- url     : https://prove2.me/theorems/532a5bd9-1661-5648-af03-2820047dddb1
-- title:
--   Prof Coh: finrank invariants fun Perm Rep tprod
-- statement:
--   The Prof Coh construction uses the finrank invariants fun Perm Rep tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L237-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L237-L242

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

theorem GroundTheory.ProfCoh.finrank_invariants_funPermRep_tprod [FiniteDimensional k N]
    [Fintype (orbitRel.Quotient Γ X)] :
    Module.finrank k ((GroundTheory.Global.funPermRep k Γ X).tprod σ).invariants =
      ∑ ω : orbitRel.Quotient Γ X, Module.finrank k (Representation.invariants (σ.comp (MulAction.stabilizer Γ ω.out).subtype)) := by sorry
