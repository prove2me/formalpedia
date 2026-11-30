-- Prove2me | Theorems.hex_70.hex_19.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_exists_monic_aeval_mem
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.exists_monic_aeval_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:29:41.788213+00:00
-- url     : https://prove2.me/theorems/701907e6-16a1-47e0-bdda-bfe973475c26
-- title:
--   Invariant Submodule Monic Polynomial: exists monic aeval mem
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the exists monic aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/ClosureOrbits/FinClosure.lean#L82-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/ClosureOrbits/FinClosure.lean#L82-L100

import Mathlib
import Definitions.hex_4f.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosureOrbits_FinClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Γ : Type*}

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.exists_monic_aeval_mem {V : Type*} [AddCommGroup V] [Module ℂ V] (C : Module.End ℂ V) (N : Submodule ℂ V)
    [FiniteDimensional ℂ (V ⧸ N)] (hN : ∀ x ∈ N, C x ∈ N) :
    ∃ q : Polynomial ℂ, q.Monic ∧ 0 < q.natDegree ∧ ∀ x, Polynomial.aeval C q x ∈ N := by sorry
