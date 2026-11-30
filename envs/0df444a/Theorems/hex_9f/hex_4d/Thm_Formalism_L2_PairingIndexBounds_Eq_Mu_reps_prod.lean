-- Prove2me | Theorems.hex_9f.hex_4d.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_reps_prod
-- name    : Formalism.L2.PairingIndexBounds.Eq.Mu.reps_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:29:01.931128+00:00
-- url     : https://prove2.me/theorems/9f4d2f41-5f29-5f8c-8518-d7125e7030d1
-- title:
--   Mu: reps prod
-- statement:
--   The Mu construction uses the reps prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L146-L149

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_aa.hex_55.Thm_UpperTheory_Reformulated_B_P9_reps_prod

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

theorem Formalism.L2.PairingIndexBounds.Eq.Mu.reps_prod {M Λ : AddSubgroup V} (p : V →+ V) (hpp : ∀ x, p (p x) = p x) (hpΛ : ∀ x ∈ Λ, p x ∈ Λ)
    (hpM : ∀ x ∈ M, p x ∈ M) {A B : Finset V} (hA : IsReps M (partP p Λ) A) (hB : IsReps M (partQ p Λ) B) :
    IsReps M Λ ((A ×ˢ B).image fun w => w.1 + w.2) := by sorry
