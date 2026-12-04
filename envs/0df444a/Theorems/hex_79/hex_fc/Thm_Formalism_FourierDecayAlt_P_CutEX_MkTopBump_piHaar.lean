-- Prove2me | Theorems.hex_79.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutEX_MkTopBump_piHaar
-- name    : Formalism.FourierDecayAlt.P.CutEX.MkTopBump.piHaar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:19:16.199869+00:00
-- url     : https://prove2.me/theorems/79fcf92b-70ae-5de2-a56e-9079a01e5b9c
-- title:
--   Mk Top Bump: pi Haar
-- statement:
--   The Mk Top Bump construction uses the pi Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMkTopBump.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMkTopBump.lean#L73-L74

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Definitions.hex_15.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopBump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEX Formalism.FourierDecayAlt.P.CutEX.MkTopBump
attribute [local instance] Formalism.FourierDecayAlt.P.CutEX.MkTopBump.bsS
attribute [local instance] Formalism.FourierDecayAlt.P.CutEX.MkTopBump.bsRC

theorem Formalism.FourierDecayAlt.P.CutEX.MkTopBump.piHaar {n p : ℕ} : (volume : Measure (Fin n → Fin p → ℂ)).IsAddHaarMeasure := by sorry
