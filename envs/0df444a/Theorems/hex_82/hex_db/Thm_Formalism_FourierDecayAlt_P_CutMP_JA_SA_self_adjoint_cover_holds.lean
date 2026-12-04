-- Prove2me | Theorems.hex_82.hex_db.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_self_adjoint_cover_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.self_adjoint_cover_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:04:39.425568+00:00
-- url     : https://prove2.me/theorems/82db2630-76e1-50ee-abe7-88dbae4b2057
-- title:
--   SA: self adjoint cover holds
-- statement:
--   The SA construction uses the self adjoint cover holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASASecCover.lean#L18-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASASecCover.lean#L18-L63

import Definitions.hex_ca.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASectionCut
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_1c.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.self_adjoint_cover_holds : SACover := by sorry
