-- Prove2me | Theorems.hex_8d.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_hasFDerivAt_q
-- name    : Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.hasFDerivAt_q
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:17:15.822074+00:00
-- url     : https://prove2.me/theorems/8dbd9878-8a49-546b-8065-9b67b5d2738c
-- title:
--   One Letter Pf: has FDeriv At q
-- statement:
--   The One Letter Pf construction uses the has FDeriv At q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L475-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L475-L478

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
open Formalism.FourierDecayAlt.P.CutSE.OneLetterPf

theorem Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.hasFDerivAt_q (t : ℂ) :
    HasFDerivAt (fun s : ℂ => s * conj s)
      (t • (Complex.conjCLE : ℂ →L[ℝ] ℂ) + conj t • ContinuousLinearMap.id ℝ ℂ) t := by sorry
