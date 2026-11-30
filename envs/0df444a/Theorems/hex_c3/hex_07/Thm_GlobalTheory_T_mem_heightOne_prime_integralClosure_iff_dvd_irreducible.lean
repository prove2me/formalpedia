-- Prove2me | Theorems.hex_c3.hex_07.Thm_GlobalTheory_T_mem_heightOne_prime_integralClosure_iff_dvd_irreducible
-- name    : GlobalTheory.T.mem_heightOne_prime_integralClosure_iff_dvd_irreducible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:56:03.626145+00:00
-- url     : https://prove2.me/theorems/c30794aa-48f7-52f7-b56c-1820302573f6
-- title:
--   T: mem height One prime integral Closure iff dvd irreducible
-- statement:
--   The T construction uses the mem height One prime integral Closure iff dvd irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHeightOnePrimeIntegralClosureIffDvdIrreduciblStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHeightOnePrimeIntegralClosureIffDvdIrreduciblStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOnePrimeIntegralClosureIffDvdIrreducibl
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_13.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOnePrimeIntegralClosureIffDvdIrreduciblStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_heightOne_prime_integralClosure_iff_dvd_irreducible : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (u : Fin d → F), AlgebraicIndependent k u → ∀ (A : Subalgebra k F) [IsFractionRing A F], A = Algebra.adjoin k (Set.range u) → ∀ (B : Subalgebra k K), B = (integralClosure A K).restrictScalars k → ∀ (Q : Ideal B), Q.IsPrime → Q.height = 1 → ∀ (t : A), Irreducible t → (∀ b : B, (b : K) = algebraMap F K t → b ∈ Q) → ∀ (a : A) (b : B), (b : K) = algebraMap F K a → (b ∈ Q ↔ t ∣ a) := by sorry
