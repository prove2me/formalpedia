-- Prove2me | Theorems.hex_8c.hex_40.Thm_GlobalTheory_DivisorDescent_descent_submodule
-- name    : GlobalTheory.DivisorDescent.descent_submodule
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:39:48.49161+00:00
-- url     : https://prove2.me/theorems/8c4058fa-abd4-4489-b8c5-ebd2901a4d86
-- title:
--   Divisor Descent: descent submodule
-- statement:
--   The Divisor Descent construction uses the descent submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivisorDescentModUnramifiedGaloisSubmodule.lean#L198-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivisorDescentModUnramifiedGaloisSubmodule.lean#L198-L332

import Mathlib
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
import Definitions.hex_c3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivisorDescentModUnramifiedGaloisSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.DivisorDescent
open IsDedekindDomain
open scoped nonZeroDivisors Pointwise

theorem GlobalTheory.DivisorDescent.descent_submodule : ∀ (A₀ R K₀ L : Type) [CommRing A₀]
    [IsDedekindDomain A₀] [CommRing R] [IsDedekindDomain R] [Field K₀] [Field L]
    [Algebra A₀ K₀] [IsFractionRing A₀ K₀] [Algebra R L] [IsFractionRing R L] [Algebra A₀ R]
    [Algebra K₀ L] [Algebra A₀ L]
    [IsScalarTower A₀ R L] [IsScalarTower A₀ K₀ L] [IsIntegralClosure R A₀ L]
    [FiniteDimensional K₀ L] [IsGalois K₀ L]
    (N : ℕ), 0 < N →
    (∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ →
      ¬ Ideal.map (algebraMap A₀ R) (Q.comap (algebraMap A₀ R)) ≤ Q ^ 2) →
    (∀ c : ClassGroup A₀, ∃ d, c = d ^ N) →
    ∀ w : L, w ≠ 0 → (∀ σ : L ≃ₐ[K₀] L, ∃ u : L, u ≠ 0 ∧ σ w = w * u ^ N) →
    ∃ (f : K₀) (J : Submodule R L), f ≠ 0 ∧ J ^ N = Submodule.span R {w / algebraMap K₀ L f} := by sorry
