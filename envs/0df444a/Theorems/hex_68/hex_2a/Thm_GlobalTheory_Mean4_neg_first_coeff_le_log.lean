-- Prove2me | Theorems.hex_68.hex_2a.Thm_GlobalTheory_Mean4_neg_first_coeff_le_log
-- name    : GlobalTheory.Mean4.neg_first_coeff_le_log
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:44:23.438378+00:00
-- url     : https://prove2.me/theorems/682a923d-2ea8-5883-a3c2-0389fc46a73d
-- title:
--   Mean4: neg first coeff le log
-- statement:
--   The Mean4 construction uses the neg first coeff le log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundLinearCoefficient.lean#L40-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundLinearCoefficient.lean#L40-L70

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NewPrimesSetDescription
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_a0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersectionStatement
import Definitions.hex_0a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLinearCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.neg_first_coeff_le_log : ∀ r : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (Φ : ℝ → Fn Y) (hh : Fn Y), ∀ B₀ a b : ℝ, 48 ≤ B₀ → 0 < Y.vol → Propor Y → FewBad Y → TestVal Φ hh r → ExactAt Φ hh B₀ a b → -a ≤ C * (Real.log B₀ + Real.log D.host.rdE) := by sorry
