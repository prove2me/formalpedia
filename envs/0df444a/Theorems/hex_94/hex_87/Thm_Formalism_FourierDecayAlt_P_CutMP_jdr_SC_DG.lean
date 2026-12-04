-- Prove2me | Theorems.hex_94.hex_87.Thm_Formalism_FourierDecayAlt_P_CutMP_jdr_SC_DG
-- name    : Formalism.FourierDecayAlt.P.CutMP.jdr_SC_DG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:09:32.018209+00:00
-- url     : https://prove2.me/theorems/9487e629-b947-545a-8d6a-ab1693893125
-- title:
--   Cut MP: jdr SC DG
-- statement:
--   The Cut MP construction uses the jdr SC DG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MirrorResidueSplittingHolds.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MirrorResidueSplittingHolds.lean#L23-L25

import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_69.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MirrorResidueSplittingHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r}

theorem Formalism.FourierDecayAlt.P.CutMP.jdr_SC_DG {z : A P (DQ P)} (hz : z ∈ Formalism.FourierDecayAlt.P.MAx3.H.SC P) : z ∈ Formalism.FourierDecayAlt.P.MAx3.H.DG P := by sorry
