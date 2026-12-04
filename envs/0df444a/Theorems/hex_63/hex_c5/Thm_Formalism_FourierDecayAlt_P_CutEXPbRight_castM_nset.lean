-- Prove2me | Theorems.hex_63.hex_c5.Thm_Formalism_FourierDecayAlt_P_CutEXPbRight_castM_nset
-- name    : Formalism.FourierDecayAlt.P.CutEXPbRight.castM_nset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:55:43.272557+00:00
-- url     : https://prove2.me/theorems/63c579b2-ca2e-5f6d-89ef-aeef0c65222b
-- title:
--   Cut EXPb Right: cast M nset
-- statement:
--   The Cut EXPb Right construction uses the cast M nset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbRight2.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbRight2.lean#L12-L18

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_00.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbRight2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXPbRight

theorem Formalism.FourierDecayAlt.P.CutEXPbRight.castM_nset {k a b : ℕ} (e : a = b) {g : B.Mat k a} (hg : g ∈ Nset k a) : D.castM e g ∈ Nset k b := by sorry
