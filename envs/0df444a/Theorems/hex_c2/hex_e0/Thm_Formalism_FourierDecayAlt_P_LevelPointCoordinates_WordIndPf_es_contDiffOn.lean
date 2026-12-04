-- Prove2me | Theorems.hex_c2.hex_e0.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_es_contDiffOn
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.es_contDiffOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:33:58.081932+00:00
-- url     : https://prove2.me/theorems/c2e093f1-9346-54d8-a61c-d17cdc1d7fc8
-- title:
--   Word Ind Pf: es cont Diff On
-- statement:
--   The Word Ind Pf construction uses the es cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordInductionOfPartsHolds.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordInductionOfPartsHolds.lean#L81-L83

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.es_contDiffOn {m n : Type} [Fintype m] [Fintype n] {f : P → Matrix m n ℂ} (hf : ES f s) :
    ContDiffOn ℝ ∞ f s := by sorry
