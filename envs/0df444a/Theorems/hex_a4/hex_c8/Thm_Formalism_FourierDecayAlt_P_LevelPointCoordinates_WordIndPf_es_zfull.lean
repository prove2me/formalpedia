-- Prove2me | Theorems.hex_a4.hex_c8.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_es_zfull
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.es_zfull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:46:07.246323+00:00
-- url     : https://prove2.me/theorems/a4c89406-4f73-5cd3-9796-75e5b9aff30b
-- title:
--   Word Ind Pf: es zfull
-- statement:
--   The Word Ind Pf construction uses the es zfull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordInductionOfPartsHolds.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordInductionOfPartsHolds.lean#L94-L103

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.es_zfull (j : ℕ) (s : Set (ℂ × (Fin j → Fin j → ℂ))) :
    ES (fun q : ℂ × (Fin j → Fin j → ℂ) => zfull (Matrix.of q.2) q.1) s := by sorry
