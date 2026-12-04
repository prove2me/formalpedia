-- Prove2me | Theorems.hex_be.hex_c5.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_es_fromRows
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.es_fromRows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:38:37.103324+00:00
-- url     : https://prove2.me/theorems/bec5dd40-c5cf-5472-9976-05a8fac40390
-- title:
--   Word Ind Pf: es from Rows
-- statement:
--   The Word Ind Pf construction uses the es from Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordInductionOfPartsHolds.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordInductionOfPartsHolds.lean#L67-L71

import Definitions.hex_e4.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_BasePointSmoothAndMem
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_f9.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordInductionOfPartsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.es_fromRows {m₁ m₂ n : Type} {A : P → Matrix m₁ n ℂ} {B' : P → Matrix m₂ n ℂ} (hA : ES A s) (hB : ES B' s) :
    ES (fun x => Matrix.fromRows (A x) (B' x)) s := by sorry
