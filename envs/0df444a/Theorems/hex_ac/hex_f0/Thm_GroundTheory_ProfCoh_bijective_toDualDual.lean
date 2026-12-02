-- Prove2me | Theorems.hex_ac.hex_f0.Thm_GroundTheory_ProfCoh_bijective_toDualDual
-- name    : GroundTheory.ProfCoh.bijective_toDualDual
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:05:17.785942+00:00
-- url     : https://prove2.me/theorems/acf01014-0629-56d7-8cf5-dcc6dee9e498
-- title:
--   Prof Coh: bijective to Dual Dual
-- statement:
--   The Prof Coh construction uses the bijective to Dual Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/TensorHomZmodDualIsoZmodMulPairing.lean#L58-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/TensorHomZmodDualIsoZmodMulPairing.lean#L58-L69

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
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
attribute [local instance 2000] Rep.hV2
attribute [local instance 3000] zmodULiftModule
variable {G : Type u} [Group G] {n : ℕ}
variable {D M : Rep.{u} (ULift.{u} ℤ) G}

theorem GroundTheory.ProfCoh.bijective_toDualDual [NeZero n] (hD : Nonempty (D ≃+ ZMod n)) [Finite M]
    (hM : ∀ m : M, n • m = 0) : Function.Bijective (toDualDual D M).hom := by sorry
