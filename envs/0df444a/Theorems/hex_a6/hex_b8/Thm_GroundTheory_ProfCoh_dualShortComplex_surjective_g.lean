-- Prove2me | Theorems.hex_a6.hex_b8.Thm_GroundTheory_ProfCoh_dualShortComplex_surjective_g
-- name    : GroundTheory.ProfCoh.dualShortComplex_surjective_g
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:05:17.85723+00:00
-- url     : https://prove2.me/theorems/a6b811b2-7122-503a-bac4-e730c3a1fbe2
-- title:
--   Prof Coh: dual Short Complex surjective g
-- statement:
--   The Prof Coh construction uses the dual Short Complex surjective g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/TensorHomZmodDualIsoZmodMulPairing.lean#L149-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/TensorHomZmodDualIsoZmodMulPairing.lean#L149-L169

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
attribute [local instance 3000] Submodule.Quotient.module
variable (D : Rep.{u} (ULift.{u} ℤ) G)
variable {D}

theorem GroundTheory.ProfCoh.dualShortComplex_surjective_g [NeZero n] (hD : Nonempty (D ≃+ ZMod n))
    {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)} (hS : S.ShortExact)
    (hn : ∀ x : S.X₂, n • x = 0) : Function.Surjective (dualShortComplex D S).g.hom := by sorry
