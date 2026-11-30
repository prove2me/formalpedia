-- Prove2me | Theorems.hex_c8.hex_4c.Thm_GlobalTheory_Mean4_exists_limFam_of_cauchy
-- name    : GlobalTheory.Mean4.exists_limFam_of_cauchy
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:44:31.771335+00:00
-- url     : https://prove2.me/theorems/c84cbec3-64cf-5ade-948e-2375aa70fe94
-- title:
--   Mean4: exists lim Fam of cauchy
-- statement:
--   The Mean4 construction uses the exists lim Fam of cauchy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitFamilyExistsOfCauchy.lean#L63-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitFamilyExistsOfCauchy.lean#L63-L102

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_60.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormOfFunctional
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormPowEqSumMonomial
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfEvalEqZeroOnOpen
import Definitions.hex_42.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyExistsOfCauchy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.exists_limFam_of_cauchy : ∀ (D : D7) (Y : ShimX D.what₂.Tau), (∀ B : ℝ, 2 ≤ B → ∀ u : Wt Y, CptGaps Y 0 u → supAbs Y u ≤ 1 → ∃ C R₀ : ℝ, ∀ R R' : ℝ, R₀ ≤ R → R ≤ R' → |Y.arDeg (setB Y B) R (linRoot u ^ (dimFl D.what₂.Tau Y.N + 1)) - Y.arDeg (setB Y B) R' (linRoot u ^ (dimFl D.what₂.Tau Y.N + 1))| ≤ C * Real.log R ^ (dimY Y + 1) / Real.sqrt R) → ∃ Φ : ℝ → Fn Y, LimFam Φ := by sorry
