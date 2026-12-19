-- Prove2me | Theorems.hex_c4.hex_27.Thm_GlobalTheory_KA_UnivNorm_mem_of_orbit_sums
-- name    : GlobalTheory.KA.UnivNorm.mem_of_orbit_sums
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T12:49:16.496185+00:00
-- url     : https://prove2.me/theorems/c4276a1b-558c-5499-bd56-9a266628e162
-- title:
--   Univ Norm: mem of orbit sums
-- statement:
--   The Univ Norm construction uses the mem of orbit sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnivNormUnramOfOrderOf.lean#L270-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnivNormUnramOfOrderOf.lean#L270-L307

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_dc.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCohomologyVanishesTameInertiaNoFixed
import Definitions.hex_f4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOne
import Definitions.hex_1d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnivNormUnramOfOrderOf
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.KA GlobalTheory.KA.UnivNorm

theorem GlobalTheory.KA.UnivNorm.mem_of_orbit_sums : ∀ (l : ℕ) [Fact l.Prime] (u : ∀ r : ℕ, (ZMod (l ^ r))ˣ), (∀ k : ℕ, ∃ r, l ^ k ∣ orderOf (u r)) → ∀ (Wo : Submodule (Qbar l) (Fin 2 → Qbar l)) (T : Matrix (Fin 2) (Fin 2) (Qbar l)), (∀ w ∈ Wo, T *ᵥ w ∈ Wo) → ∀ (b : Fin 2 → Qbar l) (a : ∀ r : ℕ, (ZMod (l ^ r))ˣ → Fin 2 → Qbar l), (∀ r x i, ‖a r x i‖ ≤ 1) → (∀ r x, a r (x * u r) - T *ᵥ a r x ∈ Wo) → (∀ r, b - ∑ x, a r x ∈ Wo) → b ∈ Wo := by sorry
