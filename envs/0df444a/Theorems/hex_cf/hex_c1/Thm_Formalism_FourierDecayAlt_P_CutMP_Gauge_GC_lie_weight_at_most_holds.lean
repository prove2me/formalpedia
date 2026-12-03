-- Prove2me | Theorems.hex_cf.hex_c1.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_lie_weight_at_most_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.lie_weight_at_most_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:40:59.936496+00:00
-- url     : https://prove2.me/theorems/cfc17e5c-1a62-591b-8590-4211ea0b875f
-- title:
--   GC: lie weight at most holds
-- statement:
--   The GC construction uses the lie weight at most holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreKLAtMost.lean#L247-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreKLAtMost.lean#L247-L441

import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_32.hex_b1.Def_Lemmata_GeneralBFactSecondAltForm_Imports
import Definitions.hex_77.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx8

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.lie_weight_at_most_holds : KLAtMost := by sorry
