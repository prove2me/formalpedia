-- Prove2me | Theorems.hex_92.hex_41.Thm_Formalism_FourierDecayAlt_P_CutSE_expansion_L2_of_decay_pairs
-- name    : Formalism.FourierDecayAlt.P.CutSE.expansion_L2_of_decay_pairs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:44:37.145159+00:00
-- url     : https://prove2.me/theorems/92412462-689c-5f22-84b4-7a752c0d306b
-- title:
--   Cut SE: expansion L2 of decay pairs
-- statement:
--   The Cut SE construction uses the expansion L2 of decay pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSE2.lean#L79-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSE2.lean#L79-L160

import Definitions.hex_22.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPCompactOfSquareDensity
import Definitions.hex_04.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelOneSquareIntegrableGeneral
import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD

theorem Formalism.FourierDecayAlt.P.CutSE.expansion_L2_of_decay_pairs (hW : WdExpand) (hE : LetterDensityExpansion) (h1 : DecayPair1) (h2 : DecayPair2) (h3 : DecayPair3)
    (h4 : DecayPair4) : LevelDensitySquareIntegrable := by sorry
