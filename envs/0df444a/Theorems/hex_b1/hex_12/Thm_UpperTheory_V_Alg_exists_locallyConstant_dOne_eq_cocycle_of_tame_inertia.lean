-- Prove2me | Theorems.hex_b1.hex_12.Thm_UpperTheory_V_Alg_exists_locallyConstant_dOne_eq_cocycle_of_tame_inertia
-- name    : UpperTheory.V.Alg.exists_locallyConstant_dOne_eq_cocycle_of_tame_inertia
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:10:26.20813+00:00
-- url     : https://prove2.me/theorems/b112fbc6-511b-52b3-8b52-564211407f72
-- title:
--   Alg: exists locally Constant d One eq cocycle of tame inertia
-- statement:
--   The Alg construction uses the exists locally Constant d One eq cocycle of tame inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ExistsLocallyConstantDOneEqCocycleOfTameInertia.lean#L119-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ExistsLocallyConstantDOneEqCocycleOfTameInertia.lean#L119-L265

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_a7.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ExistsLocallyConstantDOneEqCocycleOfTameInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.exists_locallyConstant_dOne_eq_cocycle_of_tame_inertia :
    ∀ (l : ℕ) [Fact l.Prime] (k Γ M : Type) [Field k] [CharP k l] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [T2Space Γ] [AddCommGroup M] [Module k M] [Finite M]
      (ρ : Representation k Γ M), IsOpen (ρ.ker : Set Γ) → ∀ (I N : Subgroup Γ) [I.Normal] [N.Normal], IsClosed (I : Set Γ) → IsClosed (N : Set Γ) → N ≤ I → N ≤ ρ.ker → ¬ l ∣ N.relIndex I →
      (∃ fr : Γ, (I ⊔ Subgroup.zpowers fr).topologicalClosure = ⊤) → (∀ n : ℕ, ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ I ≤ U ∧ U.index = l ^ n) →
      ∀ κ : Γ × Γ → M, IsLocallyConstant κ → (∀ s t u, ρ s (κ (t, u)) + κ (s, t * u) = κ (s * t, u) + κ (s, t)) → (∀ s t, ∀ n ∈ N, ∀ n' ∈ N, κ (s * n, t * n') = κ (s, t)) →
      ∃ a : Γ → M, IsLocallyConstant a ∧ (∀ s, ∀ n ∈ N, a (s * n) = a s) ∧ dOne ρ a = κ := by sorry
