-- Prove2me | Theorems.hex_85.hex_cc.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_mem_of_mul
-- name    : Formalism.L2.PairingIndexBounds.Eq.Mu.mem_of_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:49:45.349642+00:00
-- url     : https://prove2.me/theorems/85cc66b6-0b54-54e0-8089-d7d0ac11ff6a
-- title:
--   Mu: mem of mul
-- statement:
--   The Mu construction uses the mem of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L96-L101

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

theorem Formalism.L2.PairingIndexBounds.Eq.Mu.mem_of_mul {M Λ : AddSubgroup V} (m m' r : V →+ V) (e : ℕ) (inv : ∀ x, m' (m x) = x + e • r x)
    (hm'M : ∀ x ∈ M, m' x ∈ M) (her : ∀ x ∈ Λ, e • r x ∈ M) {x : V} (hx : x ∈ Λ) (hmx : m x ∈ M) : x ∈ M := by sorry
