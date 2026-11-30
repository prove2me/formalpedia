-- Prove2me | Theorems.hex_af.hex_e3.Thm_GlobalTheory_ClassCount_pow_mul_bound_le_exp
-- name    : GlobalTheory.ClassCount.pow_mul_bound_le_exp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:19:28.972305+00:00
-- url     : https://prove2.me/theorems/afe37965-42e3-5048-9e10-3ecf8ccb8c18
-- title:
--   Class Count: pow mul bound le exp
-- statement:
--   The Class Count construction uses the pow mul bound le exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L447-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFinsetSelfDualClassesHerm.lean#L447-L492

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount

theorem GlobalTheory.ClassCount.pow_mul_bound_le_exp (f r : ℕ) {d ℓ M : ℝ} (hf : 16 ≤ f) (hℓ : 2 ≤ ℓ) (hd0 : 0 ≤ d)
    (hd : Real.log d ≤ 4 * f * ℓ) (hr : Real.log r ≤ ℓ) (hfℓ : Real.log f ≤ 2 * ℓ) (hM0 : 0 ≤ M)
    (hM : Real.log M ≤ 30 * ℓ) :
    M ^ (2 * f * r ^ 2) *
      ((1 + 2 * max 1 ((2 * f * r : ℝ) ^ 4 * d ^ 2 / (4 * f))) ^ (2 * f * r ^ 2) *
        (r * max 1 ((2 * f * r : ℝ) ^ 4 * d ^ 2 / (4 * f))) ^ (2 * f * r ^ 2)) ≤
      Real.exp (20 * (f * r * ℓ) ^ 2) := by sorry
