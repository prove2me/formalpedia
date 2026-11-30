-- Prove2me | Theorems.hex_bc.hex_9d.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_colsV_strictMono
-- name    : Formalism.FourierDecayAlt.P.CutMP.RvB.colsV_strictMono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:50:21.308743+00:00
-- url     : https://prove2.me/theorems/bc9d4a43-14d1-5d17-bfe0-91b691512867
-- title:
--   Rv B: cols V strict Mono
-- statement:
--   The Rv B construction uses the cols V strict Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L202-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L202-L205

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RvB
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.RvB.colsV_strictMono (t : Fin (k + 1)) : StrictMono (colsV k r t) := by sorry
