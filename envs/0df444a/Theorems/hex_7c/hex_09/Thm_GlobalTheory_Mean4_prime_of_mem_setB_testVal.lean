-- Prove2me | Theorems.hex_7c.hex_09.Thm_GlobalTheory_Mean4_prime_of_mem_setB_testVal
-- name    : GlobalTheory.Mean4.prime_of_mem_setB_testVal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:44:40.94423+00:00
-- url     : https://prove2.me/theorems/7c09fdda-ef48-5b7e-b869-acdbb3cde7b0
-- title:
--   Mean4: prime of mem set B test Val
-- statement:
--   The Mean4 construction uses the prime of mem set B test Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqEmptyAddSumOfPrimeIncrements.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqEmptyAddSumOfPrimeIncrements.lean#L22-L29

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_fd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqEmptyAddSumOfPrimeIncrements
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

theorem GlobalTheory.Mean4.prime_of_mem_setB_testVal {D : D7} (Y : ShimX D.what₂.Tau) (B : ℝ) : ∀ p ∈ setB Y B, p.Prime := by sorry
