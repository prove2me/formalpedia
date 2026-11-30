-- Prove2me | Theorems.hex_d0.hex_32.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_reps_image_inv
-- name    : Formalism.L2.PairingIndexBounds.Eq.Mu.reps_image_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:28:40.277679+00:00
-- url     : https://prove2.me/theorems/d032dc26-e2fe-5517-855d-d6b1ee485c4a
-- title:
--   Mu: reps image inv
-- statement:
--   The Mu construction uses the reps image inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L126-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L126-L144

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}

theorem Formalism.L2.PairingIndexBounds.Eq.Mu.reps_image_inv {M Λ Λ' : AddSubgroup V} {S : Finset V} (hS : IsReps M Λ S) (σ : V →+ V)
    (hσσ : ∀ x, σ (σ x) = x) (hΛ : ∀ x ∈ Λ, σ x ∈ Λ') (hΛ' : ∀ x ∈ Λ', σ x ∈ Λ) (hM : ∀ x ∈ M, σ x ∈ M) :
    IsReps M Λ' (S.image σ) := by sorry
