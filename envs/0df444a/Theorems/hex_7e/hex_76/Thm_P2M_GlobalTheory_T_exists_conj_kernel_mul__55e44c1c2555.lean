-- Prove2me | Theorems.hex_7e.hex_76.Thm_P2M_GlobalTheory_T_exists_conj_kernel_mul__55e44c1c2555
-- name    : P2M_GlobalTheory_T_exists_conj_kernel_mul__55e44c1c2555
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:08.666121+00:00
-- url     : https://prove2.me/theorems/7e76433c-4abf-5ddf-9ff4-d00bb99f7879
-- title:
--   P2 M Global Theory T exists conj kernel mul  55e44c1c2555: P2 M Global Theory T exists conj kernel mul  55e44c1c2555
-- statement:
--   The P2 M Global Theory T exists conj kernel mul  55e44c1c2555 construction uses the P2 M Global Theory T exists conj kernel mul  55e44c1c2555 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjKernelMulStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjKernelMulStatement.lean#L10-L11

import Mathlib
import Definitions.hex_06.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjKernelMul
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_a3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjKernelMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_conj_kernel_mul__55e44c1c2555 : ∀ (p : ℕ) (F : IntermediateField ℚ ℂ) (L : PeriodPair) (t : ℂ), p.Prime → p % 4 = 3 → 3 < p → Datum p F L t → ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ F, σ x = x) → ∃ c : ℕ, ¬ p ∣ c ∧ ∀ k : ℕ, GlobalTheory.ConjPoint.IsConj L L σ ((k : ℂ) * t) ((k : ℂ) * ((c : ℂ) * t)) := by sorry

alias «GlobalTheory».«T».«exists_conj_kernel_mul'» := P2M_GlobalTheory_T_exists_conj_kernel_mul__55e44c1c2555
