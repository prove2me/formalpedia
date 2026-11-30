-- Prove2me | Theorems.hex_70.hex_81.Thm_GlobalTheory_JacVal_mem_iff_dvd_of_height_one
-- name    : GlobalTheory.JacVal.mem_iff_dvd_of_height_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:51:46.475158+00:00
-- url     : https://prove2.me/theorems/7081244f-edab-59aa-b298-4e4c05cc97be
-- title:
--   Jac Val: mem iff dvd of height one
-- statement:
--   The Jac Val construction uses the mem iff dvd of height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHeightOnePrimeIntegralClosureIffDvdIrreducibl.lean#L9-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHeightOnePrimeIntegralClosureIffDvdIrreducibl.lean#L9-L64

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_cd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOnePrimeIntegralClosureIffDvdIrreducibl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
noncomputable section
open GlobalTheory GlobalTheory.JacVal

theorem GlobalTheory.JacVal.mem_iff_dvd_of_height_one : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (u : Fin d → F), AlgebraicIndependent k u → ∀ (A : Subalgebra k F) [IsFractionRing A F], A = Algebra.adjoin k (Set.range u) → ∀ (B : Subalgebra k K), B = (integralClosure A K).restrictScalars k → ∀ (Q : Ideal B), Q.IsPrime → Q.height = 1 → ∀ (t : A), Irreducible t → (∀ b : B, (b : K) = algebraMap F K t → b ∈ Q) → ∀ (a : A) (b : B), (b : K) = algebraMap F K a → (b ∈ Q ↔ t ∣ a) := by sorry
