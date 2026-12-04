-- Prove2me | Theorems.hex_bb.hex_88.Thm_P2M_GlobalTheory_GKLie_single_mul_single__47c160de2f2d
-- name    : P2M_GlobalTheory_GKLie_single_mul_single__47c160de2f2d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:07:04.493298+00:00
-- url     : https://prove2.me/theorems/bb8890a9-2975-5ad2-b2f0-efaeb6ffaff8
-- title:
--   P2 M Global Theory GKLie single mul single  47c160de2f2d: P2 M Global Theory GKLie single mul single  47c160de2f2d
-- statement:
--   The P2 M Global Theory GKLie single mul single  47c160de2f2d construction uses the P2 M Global Theory GKLie single mul single  47c160de2f2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlRelationsOnKFiniteVectors.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlRelationsOnKFiniteVectors.lean#L44-L48

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_de.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GelfandTraceConjInvertibleScalarMatrixStatement
import Definitions.hex_03.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ElementaryTracePowerCyclicWordsStatement
import Definitions.hex_a6.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FreeAlgebraLiftMonoidSumStatement
import Definitions.hex_e3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixCoefficientDerivativeFormulaStatement
import Definitions.hex_3f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedRepConjMaxCompactIntertwinesStatement
import Definitions.hex_b2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
open GlobalTheory GlobalTheory.GKLie

theorem P2M_GlobalTheory_GKLie_single_mul_single__47c160de2f2d {n : ℕ} (a b c d : Fin n) :
    (single a b (1 : ℂ)) * single c d 1 = if b = c then single a d 1 else 0 := by sorry

alias «GlobalTheory».«GKLie».«single_mul_single'» := P2M_GlobalTheory_GKLie_single_mul_single__47c160de2f2d
