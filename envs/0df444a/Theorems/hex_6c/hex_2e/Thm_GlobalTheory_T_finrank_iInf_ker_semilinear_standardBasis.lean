-- Prove2me | Theorems.hex_6c.hex_2e.Thm_GlobalTheory_T_finrank_iInf_ker_semilinear_standardBasis
-- name    : GlobalTheory.T.finrank_iInf_ker_semilinear_standardBasis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:53:16.932196+00:00
-- url     : https://prove2.me/theorems/6c2e2c18-a12c-5e44-b4fc-e0fef5492da2
-- title:
--   T: finrank i Inf ker semilinear standard Basis
-- statement:
--   The T construction uses the finrank i Inf ker semilinear standard Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankIInfKerSemilinearStandardBasisStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankIInfKerSemilinearStandardBasisStatement.lean#L7-L8

import Mathlib
import Definitions.hex_13.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIInfKerSemilinearStandardBasis
import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_d2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIInfKerSemilinearStandardBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_iInf_ker_semilinear_standardBasis : ∀ (K V ι : Type) [Field K] [AddCommGroup V] [Module ℂ V] [Finite ι] (σ : K →+* ℂ) (N : ℕ) (f : (Fin N → K) →ₛₗ[σ] V), (LinearIndependent ℂ fun k => f (Pi.single k 1)) → Submodule.span ℂ (Set.range f) = ⊤ → ∀ (a : ι → (Fin N → K) →ₗ[K] (Fin N → K)) (a' : ι → V →ₗ[ℂ] V), (∀ i v, a' i (f v) = f (a i v)) → finrank ℂ (⨅ i, LinearMap.ker (a' i) : Submodule ℂ V) = finrank K (⨅ i, LinearMap.ker (a i) : Submodule K (Fin N → K)) := by sorry
