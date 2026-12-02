-- Prove2me | Theorems.hex_4e.hex_ab.Thm_GroundTheory_ProfCoh_tensorHom_dualEvalAt
-- name    : GroundTheory.ProfCoh.tensorHom_dualEvalAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:05:17.602159+00:00
-- url     : https://prove2.me/theorems/4eab4f8f-c792-5de8-9ad5-f0478b819b63
-- title:
--   Prof Coh: tensor Hom dual Eval At
-- statement:
--   The Prof Coh construction uses the tensor Hom dual Eval At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/TensorHomZmodDualIsoZmodMulPairing.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/TensorHomZmodDualIsoZmodMulPairing.lean#L90-L99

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
variable {k : Type u} [CommRing k]

theorem GroundTheory.ProfCoh.tensorHom_dualEvalAt (D X : Rep.{u} k G) (x : X) (hx : ∀ g : G, X.ρ g x = x)
    (μ : X ⊗ D ⟶ D) (h : ∀ (a : X) (ν : X →ₗ[k] D), μ.hom (a ⊗ₜ[k] ν x : (X ⊗ D : Rep k G)) = ν a) :
    (𝟙 X ⊗ₘ dualEvalAt D X x hx) ≫ μ = evalPairing D X := by sorry
