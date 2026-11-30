-- Prove2me | Theorems.hex_4b.hex_89.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_tripleSum_eq
-- name    : Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:01:06.890222+00:00
-- url     : https://prove2.me/theorems/4b892616-f21f-5e2b-859b-591738b2cc53
-- title:
--   Mu: triple Sum eq
-- statement:
--   The Mu construction uses the triple Sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L41-L42

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_86.hex_00.Thm_Formalism_L2_Th1_H_Tri_tripleSum_eq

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

theorem Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_eq (H : Sesq V) (α : V → ℂ) (Λ₁ : AddSubgroup V) (S₂ S₃ : Finset V) :
    tripleSum H α Λ₁ S₂ S₃ = ∑ z ∈ S₃, ∑ y ∈ S₂, tf H α Λ₁ z y := by sorry
