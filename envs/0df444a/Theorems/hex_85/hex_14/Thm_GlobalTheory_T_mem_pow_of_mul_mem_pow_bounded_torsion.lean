-- Prove2me | Theorems.hex_85.hex_14.Thm_GlobalTheory_T_mem_pow_of_mul_mem_pow_bounded_torsion
-- name    : GlobalTheory.T.mem_pow_of_mul_mem_pow_bounded_torsion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:07:57.558572+00:00
-- url     : https://prove2.me/theorems/8514be0b-d0a9-5c57-9047-e713d8ea38aa
-- title:
--   T: mem pow of mul mem pow bounded torsion
-- statement:
--   The T construction uses the mem pow of mul mem pow bounded torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPowOfMulMemPowBoundedTorsionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPowOfMulMemPowBoundedTorsionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPowOfMulMemPowBoundedTorsion
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPowOfMulMemPowBoundedTorsionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_pow_of_mul_mem_pow_bounded_torsion : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] (d : A) (N : ℕ), d ∈ nonZeroDivisors A → (∀ (x : A) (m : ℕ), (l : A) ^ m * x ∈ Ideal.span {d} → (l : A) ^ N * x ∈ Ideal.span {d}) → ∀ (n : ℕ) (z : A), d * z ∈ (Ideal.span {(l : A)} ⊔ Ideal.span {d}) ^ (2 * (n + N + 1)) → z ∈ (Ideal.span {(l : A)} ⊔ Ideal.span {d}) ^ n := by sorry
