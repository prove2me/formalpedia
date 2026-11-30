-- Prove2me | Theorems.hex_69.hex_27.Thm_GlobalTheory_T_powerSeries_eq_C_of_subst_fixed_not_root_of_unity
-- name    : GlobalTheory.T.powerSeries_eq_C_of_subst_fixed_not_root_of_unity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:47:15.517158+00:00
-- url     : https://prove2.me/theorems/6927cf5a-76d3-5e26-a1a4-e710f06818fd
-- title:
--   T: power Series eq C of subst fixed not root of unity
-- statement:
--   The T construction uses the power Series eq C of subst fixed not root of unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowerSeriesEqCOfSubstFixedNotRootOfUnityStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowerSeriesEqCOfSubstFixedNotRootOfUnityStatement.lean#L9-L10

import Mathlib
import Definitions.hex_58.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesEqCOfSubstFixedNotRootOfUnity
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_78.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesEqCOfSubstFixedNotRootOfUnityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.powerSeries_eq_C_of_subst_fixed_not_root_of_unity : ∀ (L : Type) [Field L] (y : PowerSeries L), PowerSeries.constantCoeff y = 0 → (∀ k : ℕ, 0 < k → (PowerSeries.coeff 1 y) ^ k ≠ 1) → ∀ a : PowerSeries L, (PowerSeries.subst y a : PowerSeries L) = a → a = PowerSeries.C (PowerSeries.constantCoeff a) := by sorry
