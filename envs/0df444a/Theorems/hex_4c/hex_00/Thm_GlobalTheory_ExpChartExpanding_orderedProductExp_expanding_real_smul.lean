-- Prove2me | Theorems.hex_4c.hex_00.Thm_GlobalTheory_ExpChartExpanding_orderedProductExp_expanding_real_smul
-- name    : GlobalTheory.ExpChartExpanding.orderedProductExp_expanding_real_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:10:42.386074+00:00
-- url     : https://prove2.me/theorems/4c00ad69-99b4-5670-9fec-53b513ef6bb9
-- title:
--   Exp Chart Expanding: ordered Product Exp expanding real smul
-- statement:
--   The Exp Chart Expanding construction uses the ordered Product Exp expanding real smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L176-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L176-L214

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.ExpChartExpanding
open scoped Matrix.Norms.Frobenius

theorem GlobalTheory.ExpChartExpanding.orderedProductExp_expanding_real_smul (n : ℕ) (E : Fin (n ^ 2) → Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (hs0 : 0 ≤ s)
    (h : ∀ i j, ((E i * (E j)ᴴ).trace).re = if i = j then 1 else 0)
    (t t' : Fin (n ^ 2) → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 s ∧ t' i ∈ Set.Icc 0 s) :
    Real.sqrt (∑ i, (t i - t' i) ^ 2) * (1 - n * (Real.exp (3 * n ^ 2 * s) - 1)) ≤
      Real.sqrt (hs ((List.ofFn fun i => NormedSpace.exp (t i • E i)).prod -
        (List.ofFn fun i => NormedSpace.exp (t' i • E i)).prod)) := by sorry
