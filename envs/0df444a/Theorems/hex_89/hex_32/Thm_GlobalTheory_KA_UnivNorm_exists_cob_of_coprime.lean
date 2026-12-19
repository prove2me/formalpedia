-- Prove2me | Theorems.hex_89.hex_32.Thm_GlobalTheory_KA_UnivNorm_exists_cob_of_coprime
-- name    : GlobalTheory.KA.UnivNorm.exists_cob_of_coprime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T12:41:56.09393+00:00
-- url     : https://prove2.me/theorems/89323285-731c-5b27-b90d-fe2cc08655ee
-- title:
--   Univ Norm: exists cob of coprime
-- statement:
--   The Univ Norm construction uses the exists cob of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnivNormUnramOfOrderOf.lean#L199-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnivNormUnramOfOrderOf.lean#L199-L233

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_dc.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCohomologyVanishesTameInertiaNoFixed
import Definitions.hex_f4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOne
import Definitions.hex_1d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnivNormUnramOfOrderOf
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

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

theorem GlobalTheory.KA.UnivNorm.exists_cob_of_coprime : ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (l : ℕ) [Fact l.Prime] (ρ : Γ →* GL (Fin 2) (Qbar l)) (z : Γ → Fin 2 → Qbar l) (J : Subgroup Γ), (∀ U : Subgroup J, U.Normal → IsOpen (U : Set J) → U.index.Coprime l) → (∀ i k, Continuous fun s => (ρ s : Matrix (Fin 2) (Fin 2) (Qbar l)) i k) → (∀ s i k, ‖(ρ s : Matrix (Fin 2) (Fin 2) (Qbar l)) i k‖ ≤ 1) → (∀ i, Continuous fun s => z s i) → (∀ s i, ‖z s i‖ ≤ 1) → (∀ s ∈ J, ∀ t ∈ J, z (s * t) = z s + (ρ s : Matrix (Fin 2) (Fin 2) (Qbar l)) *ᵥ z t) → ∃ v : Fin 2 → Qbar l, (∀ i, ‖v i‖ ≤ 1) ∧ ∀ j ∈ J, z j = (ρ j : Matrix (Fin 2) (Fin 2) (Qbar l)) *ᵥ v - v := by sorry
