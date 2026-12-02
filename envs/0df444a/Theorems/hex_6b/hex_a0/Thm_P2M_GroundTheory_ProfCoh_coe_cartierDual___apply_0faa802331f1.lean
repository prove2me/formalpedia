-- Prove2me | Theorems.hex_6b.hex_a0.Thm_P2M_GroundTheory_ProfCoh_coe_cartierDual___apply_0faa802331f1
-- name    : P2M_GroundTheory_ProfCoh_coe_cartierDual___apply_0faa802331f1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:48.779853+00:00
-- url     : https://prove2.me/theorems/6ba0f3c3-b893-5c3a-a155-df8aec88c85a
-- title:
--   P2 M Ground Theory Prof Coh coe cartier Dual   apply 0faa802331f1: P2 M Ground Theory Prof Coh coe cartier Dual   apply 0faa802331f1
-- statement:
--   The P2 M Ground Theory Prof Coh coe cartier Dual   apply 0faa802331f1 construction uses the P2 M Ground Theory Prof Coh coe cartier Dual   apply 0faa802331f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CartierDualDefs.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CartierDualDefs.lean#L53-L58

import Mathlib
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_a9.hex_ff.Def_GroundTheory_ProfiniteCohomology_CartierDualDefs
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
variable (K L : Type u) [Field K] [Field L] [Algebra K L]
variable {K L}

theorem P2M_GroundTheory_ProfCoh_coe_cartierDual___apply_0faa802331f1 (M : Rep.{u} (ULift.{u} ℤ) Gal(L/K)) (σ : Gal(L/K))
    (f : M →ₗ[ULift.{u} ℤ] galUnits.{u} K L) (m : M) :
    ((Additive.toMul (((cartierDual K L M).ρ σ f : M →ₗ[ULift.{u} ℤ] galUnits.{u} K L) m) :
      Lˣ) : L) =
      σ ((Additive.toMul (f (M.ρ σ⁻¹ m)) : Lˣ) : L) := by sorry

alias «GroundTheory».«ProfCoh».«coe_cartierDual_ρ_apply» := P2M_GroundTheory_ProfCoh_coe_cartierDual___apply_0faa802331f1
