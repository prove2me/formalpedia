-- Prove2me | Theorems.hex_61.hex_da.Thm_UpperTheory_TorsionCardinalitySetup_Setup_core2
-- name    : UpperTheory.TorsionCardinalitySetup.Setup.core2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:19:45.947487+00:00
-- url     : https://prove2.me/theorems/61da49a5-a415-5c09-8ef6-a95742c955bb
-- title:
--   Setup: core2
-- statement:
--   The Setup construction uses the core2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L245-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L245-L308

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmulStatement
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromPStatement
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmulStatement
import Definitions.hex_35.hex_d5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TraceIdentityOfTjElement
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_9e.hex_6d.Thm_GlobalTheory_CxPts_ev_add
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.TorsionCardinalitySetup
variable {R La V P : Type} [CommRing R] [AddCommGroup La] [Module R La] [AddCommGroup V] [Module R V] [Group P]
variable {Λ : Submodule R V} {ι : La →ₗ[R] V} {H₀ U U' J : V →ₗ[R] V} {M : ℕ}

theorem UpperTheory.TorsionCardinalitySetup.Setup.core2 (S : Setup Λ ι H₀ U U' J M) (ev : La → P) (act : R → P → P) (Kp : P → Prop)
    (ev_lin : ∀ c x, ev (c • x) = act c (ev x))
    (ev_ker : ∀ x, ev x = 1 → ∃ y, x = M • y)
    (ev_ker' : ∀ y, ev (M • y) = 1)
    (ev_add : ∀ x y, ev (x + y) = ev x * ev y)
    (ev_K : ∀ x, Kp (ev x) ↔ ∃ v ∈ Λ, H₀ (U (ι x)) = M • v)
    (K_ev : ∀ g, Kp g → ∃ x, g = ev x)
    (𝔴 : Ideal R) [h𝔴 : 𝔴.IsMaximal] (s : R) (hs : s ∉ 𝔴)
    (kill : ∀ y ∈ 𝔴, ∀ v ∈ Λ, ∃ v' ∈ Λ, H₀ v' = (s * y) • v)
    (C : AddSubgroup V) (hC : ∀ v, v ∈ C ↔ v ∈ Λ.map H₀ ⊔ 𝔴 • Λ) :
    Nat.card {g // Kp g ∧ ∀ y ∈ 𝔴, act y g = 1} = C.relIndex Λ.toAddSubgroup := by sorry
