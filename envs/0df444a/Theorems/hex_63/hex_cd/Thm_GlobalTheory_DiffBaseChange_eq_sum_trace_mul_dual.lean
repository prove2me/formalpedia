-- Prove2me | Theorems.hex_63.hex_cd.Thm_GlobalTheory_DiffBaseChange_eq_sum_trace_mul_dual
-- name    : GlobalTheory.DiffBaseChange.eq_sum_trace_mul_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:54:07.694678+00:00
-- url     : https://prove2.me/theorems/63cd8b47-4694-5e6f-90a0-d712098f2ec7
-- title:
--   Diff Base Change: eq sum trace mul dual
-- statement:
--   The Diff Base Change construction uses the eq sum trace mul dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MapDifferentLeDifferentSupIntermediateField.lean#L33-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MapDifferentLeDifferentSupIntermediateField.lean#L33-L72

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_6a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MapDifferentLeDifferentSupIntermediateField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped IntermediateField nonZeroDivisors
open GlobalTheory GlobalTheory.DiffBaseChange

theorem GlobalTheory.DiffBaseChange.eq_sum_trace_mul_dual {F E L : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra F L] (j : E →+* L) (u : L →+* ℂ)
    (hgen : ∀ ρ : L →+* ℂ, (∀ x : F, ρ (algebraMap F L x) = u (algebraMap F L x)) →
      (∀ x : E, ρ (j x) = u (j x)) → ρ = u)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ E) (y : L) :
    y = ∑ i, algebraMap F L (Algebra.trace F L (y * j (b i))) * j (b.traceDual i) := by sorry
