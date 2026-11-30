-- Prove2me | Theorems.hex_81.hex_a6.Thm_GlobalTheory_FockAnalytic_omAct_bound
-- name    : GlobalTheory.FockAnalytic.omAct_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:21:50.269781+00:00
-- url     : https://prove2.me/theorems/81a6df7b-43d5-5bcf-b246-470391511521
-- title:
--   Fock Analytic: om Act bound
-- statement:
--   The Fock Analytic construction uses the om Act bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionPowAnalyticVectorNormLe.lean#L99-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionPowAnalyticVectorNormLe.lean#L99-L115

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_e6.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockNormBoundsMulXPderivStatement
import Definitions.hex_67.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionPowAnalyticVectorNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockAnalytic
variable {p q r s : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Pol p q r s →ₗ[ℂ] H}

theorem GlobalTheory.FockAnalytic.omAct_bound (h : IsFockIP ι) (Y : Matrix (Ln p q r s) (Ln p q r s) ℂ) (d : ℕ)
    (P : Pol p q r s) (hP : P.totalDegree ≤ d) :
    (omAct p q r s Y P).totalDegree ≤ d + 2 ∧
      ‖ι (omAct p q r s Y P)‖ ≤ (∑ l, ∑ l', ‖Y l l'‖) * (((d : ℝ) + 2) * ‖ι P‖) := by sorry
