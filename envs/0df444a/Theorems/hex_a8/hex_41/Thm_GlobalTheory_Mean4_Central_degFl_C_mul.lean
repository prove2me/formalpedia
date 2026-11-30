-- Prove2me | Theorems.hex_a8.hex_41.Thm_GlobalTheory_Mean4_Central_degFl_C_mul
-- name    : GlobalTheory.Mean4.Central.degFl_C_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:43:37.105272+00:00
-- url     : https://prove2.me/theorems/a84189db-1a00-567d-9bd0-e87584d17bd9
-- title:
--   Central: deg Fl C mul
-- statement:
--   The Central construction uses the deg Fl C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatValueCoefficientBound.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatValueCoefficientBound.lean#L25-L30

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_6c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSum
import Definitions.hex_57.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatValueCoefficientBound
import Theorems.hex_8d.hex_5a.Thm_Formalism_DegreeFormula_PPowSum_degFl_C_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.Central

theorem GlobalTheory.Mean4.Central.degFl_C_mul (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (c : ℝ) (Q : Pol ι N) :
    degFl ι N (C c * Q) = c * degFl ι N Q := by sorry
