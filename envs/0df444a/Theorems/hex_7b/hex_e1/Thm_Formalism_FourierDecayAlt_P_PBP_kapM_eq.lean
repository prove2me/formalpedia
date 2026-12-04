-- Prove2me | Theorems.hex_7b.hex_e1.Thm_Formalism_FourierDecayAlt_P_PBP_kapM_eq
-- name    : Formalism.FourierDecayAlt.P.PBP.kapM_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:19:10.476525+00:00
-- url     : https://prove2.me/theorems/7be1f659-2a6f-52ac-b73d-7b0097515648
-- title:
--   PBP: kap M eq
-- statement:
--   The PBP construction uses the kap M eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ActOneVariableSmul.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ActOneVariableSmul.lean#L21-L24

import Definitions.hex_d2.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointMemDomain
import Definitions.hex_e7.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadJ
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_76.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActOneVariableSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.LevelPointCoordinates

theorem Formalism.FourierDecayAlt.P.PBP.kapM_eq (P : M.Par) (j : ℕ) : kapM (P.r - j) P.k = kapJ P j := by sorry
