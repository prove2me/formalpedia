-- Prove2me | Theorems.hex_d2.hex_43.Thm_GlobalTheory_Mean4_linRoot_pow_homog_lower
-- name    : GlobalTheory.Mean4.linRoot_pow_homog_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:51:42.593137+00:00
-- url     : https://prove2.me/theorems/d243625f-a34e-5784-b216-639bacf45ebc
-- title:
--   Mean4: lin Root pow homog lower
-- statement:
--   The Mean4 construction uses the lin Root pow homog lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundFromExactAsymptotic.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundFromExactAsymptotic.lean#L21-L30

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_9a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreePosRegularDominantStatement
import Definitions.hex_2f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneousStatement
import Definitions.hex_59.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalLinearRootPowerStatement
import Definitions.hex_7c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentredBlockSumBounds
import Definitions.hex_70.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundNumericalEnd
import Definitions.hex_79.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorAlgebraicStatement
import Definitions.hex_1d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLinearCoefficientStatement
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatValueCoefficientBoundStatement
import Definitions.hex_64.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThresholdAndLogComparisonStatement
import Definitions.hex_58.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NewPrimesSetDescriptionStatement
import Definitions.hex_23.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundFromExactAsymptotic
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

theorem GlobalTheory.Mean4.linRoot_pow_homog_lower {ι : Type} [Fintype ι] {N : ℕ} (u : ι → Fin N → ℝ) (n : ℕ) :
    (linRoot u ^ n).IsHomogeneous n := by sorry
