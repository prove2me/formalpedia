-- Prove2me | Theorems.hex_9e.hex_13.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_averaging_bump_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.averaging_bump_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:38:04.788855+00:00
-- url     : https://prove2.me/theorems/9e13146c-1973-54e9-9516-600d5f5d0861
-- title:
--   SA: averaging bump holds
-- statement:
--   The SA construction uses the averaging bump holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACBump.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACBump.lean#L16-L37

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Definitions.hex_f6.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACCut
import Definitions.hex_6b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellOpenDomain
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_8b.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACBump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open Formalism.FourierDecayAlt
open Formalism.REAL Formalism.QuantumDeterminants
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.averaging_bump_holds : ACBump := by sorry
