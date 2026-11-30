-- Prove2me | Theorems.hex_5c.hex_87.Thm_GlobalTheory_RestTest_degFl_chLie
-- name    : GlobalTheory.RestTest.degFl_chLie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:36:52.137187+00:00
-- url     : https://prove2.me/theorems/5c877324-929f-5102-b600-4544e0a150be
-- title:
--   Rest Test: deg Fl ch Lie
-- statement:
--   The Rest Test construction uses the deg Fl ch Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestClassSelfIntersection.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestClassSelfIntersection.lean#L71-L80

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_3f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClassDegreeComputationsStatement
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Definitions.hex_22.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeRenameInvariantStatement
import Definitions.hex_0d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersection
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
open GlobalTheory GlobalTheory.RestTest

theorem GlobalTheory.RestTest.degFl_chLie {D : D7} {N : ℕ} (j : ℕ) (σ : EmbC D) (τ : D.what₂.Tau) :
    degFl D.what₂.Tau N (chLie j 1 σ * curveCl D.what₂.Tau N j) =
      degFl D.what₂.Tau N (pLow j τ 1 * curveCl D.what₂.Tau N j) := by sorry
