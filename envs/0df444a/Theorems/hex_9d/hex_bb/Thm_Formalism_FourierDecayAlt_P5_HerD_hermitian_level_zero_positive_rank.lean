-- Prove2me | Theorems.hex_9d.hex_bb.Thm_Formalism_FourierDecayAlt_P5_HerD_hermitian_level_zero_positive_rank
-- name    : Formalism.FourierDecayAlt.P5.HerD.hermitian_level_zero_positive_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:05:31.273616+00:00
-- url     : https://prove2.me/theorems/9dbb74c2-5e13-54ff-92fa-eb922afc25ce
-- title:
--   Her D: hermitian level zero positive rank
-- statement:
--   The Her D construction uses the hermitian level zero positive rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ResidueSquareIntegrablePositiveRank.lean#L210-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ResidueSquareIntegrablePositiveRank.lean#L210-L215

import Definitions.hex_8e.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SendsToAlgMulAlg
import Definitions.hex_f9.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueSquareIntegrablePositiveRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P5.HerD.hermitian_level_zero_positive_rank : HermitianLevelZeroPositiveRank := by sorry
