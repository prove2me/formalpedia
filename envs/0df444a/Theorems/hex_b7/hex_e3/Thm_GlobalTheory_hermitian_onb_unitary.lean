-- Prove2me | Theorems.hex_b7.hex_e3.Thm_GlobalTheory_hermitian_onb_unitary
-- name    : GlobalTheory.hermitian_onb_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:28:49.513231+00:00
-- url     : https://prove2.me/theorems/b7e36994-3ab2-468b-8417-37ab88bf90aa
-- title:
--   Global Theory: hermitian onb unitary
-- statement:
--   The Global Theory construction uses the hermitian onb unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositiveFormOrthonormalBasisUnitary.lean#L7-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositiveFormOrthonormalBasisUnitary.lean#L7-L60

import Mathlib
import Definitions.hex_3e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveFormOrthonormalBasisUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open scoped ComplexConjugate

theorem GlobalTheory.hermitian_onb_unitary (Wt : Type) [AddCommGroup Wt] [Module ℂ Wt] (S : Submodule ℂ Wt)
    [FiniteDimensional ℂ S] (Bf : S →ₗ⋆[ℂ] S →ₗ[ℂ] ℂ)
    (hsym : ∀ x y, Bf y x = starRingEnd ℂ (Bf x y)) (hpos : ∀ x, x ≠ 0 → 0 < (Bf x x).re) :
    ∃ (m : ℕ) (b : Fin m → S), (∀ i j, Bf (b i) (b j) = if i = j then 1 else 0) ∧
      Submodule.span ℂ (Set.range b) = ⊤ ∧
      ∀ T : S →ₗ[ℂ] S, (∀ x y, Bf (T x) (T y) = Bf x y) →
        (∀ j, T (b j) = ∑ i, Bf (b i) (T (b j)) • b i) ∧
        Matrix.of (fun i j => Bf (b i) (T (b j))) ∈ Matrix.unitaryGroup (Fin m) ℂ := by sorry
