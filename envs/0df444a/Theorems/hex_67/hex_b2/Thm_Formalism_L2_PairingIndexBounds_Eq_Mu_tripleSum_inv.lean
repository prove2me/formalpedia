-- Prove2me | Theorems.hex_67.hex_b2.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_tripleSum_inv
-- name    : Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:28:28.740569+00:00
-- url     : https://prove2.me/theorems/67b2e397-f695-5799-b012-3d8825ddc073
-- title:
--   Mu: triple Sum inv
-- statement:
--   The Mu construction uses the triple Sum inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L223-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L223-L239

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

theorem Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_inv (σ : V →+ V) (hσσ : ∀ x, σ (σ x) = x) (hσH : ∀ x y, H (σ x) (σ y) = H x y)
    (hσα : ∀ x, α (σ x) = α x) (hσ1 : ∀ x ∈ Λ₁, σ x ∈ Λ₁) (A₂ A₃ : Finset V) :
    tripleSum H α Λ₁ (A₂.image σ) (A₃.image σ) = tripleSum H α Λ₁ A₂ A₃ := by sorry
