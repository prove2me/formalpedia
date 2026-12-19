-- Prove2me | Theorems.hex_77.hex_b1.Thm_GlobalTheory_KA_UnivNorm_exists_conj_norm
-- name    : GlobalTheory.KA.UnivNorm.exists_conj_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T12:50:53.245489+00:00
-- url     : https://prove2.me/theorems/77b1ea06-395c-56b2-89c3-aa571e3c4170
-- title:
--   Univ Norm: exists conj norm
-- statement:
--   The Univ Norm construction uses the exists conj norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnivNormUnramOfOrderOf.lean#L235-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnivNormUnramOfOrderOf.lean#L235-L268

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_dc.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCohomologyVanishesTameInertiaNoFixed
import Definitions.hex_f4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOne
import Definitions.hex_1d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnivNormUnramOfOrderOf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range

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

theorem GlobalTheory.KA.UnivNorm.exists_conj_norm : ∀ (Γ : Type) [Group Γ] (K : Type) [Field K] (X : Type) [Monoid X] (ρ : Γ →* GL (Fin 2) K) (κ : Γ →* X) (Y : Γ → X → Fin 2 → K) (I J : Subgroup Γ) (γ φ : Γ) (N : ℕ) (x : X) (v : Fin 2 → K), ShCoc (fun s => (ρ s : Matrix (Fin 2) (Fin 2) K)) κ Y → (∀ s ∈ I, κ s = 1) → J ≤ I → γ ∈ I → (∀ j ∈ J, φ * j * φ⁻¹ ∈ J) → (∃ j ∈ J, φ * γ * φ⁻¹ = γ ^ N * j) → (∀ j ∈ J, Y j x = (ρ j : Matrix (Fin 2) (Fin 2) K) *ᵥ v - v) → ∃ v' : Fin 2 → K, (∀ j ∈ J, Y j (x * κ φ) = (ρ j : Matrix (Fin 2) (Fin 2) K) *ᵥ v' - v') ∧ Y γ (x * κ φ) - (((ρ γ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *ᵥ v' - v') = (((ρ φ⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * ∑ i ∈ Finset.range N, ((ρ γ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ^ i) *ᵥ (Y γ x - (((ρ γ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *ᵥ v - v)) := by sorry
