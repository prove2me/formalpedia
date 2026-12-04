-- Prove2me | Theorems.hex_92.hex_ca.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_lvL_pb
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.lvL_pb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:20.764155+00:00
-- url     : https://prove2.me/theorems/92ca0ee6-454f-56b0-b086-7bc9e49aac30
-- title:
--   SA: lv L pb
-- statement:
--   The SA construction uses the lv L pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L99-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOpModelAdj.lean#L99-L100

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Definitions.hex_a0.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpModelAdj
import Theorems.hex_7d.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
noncomputable section
variable (P : M.Par)
variable {P}
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hL

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.lvL_pb (l : Fin P.r) : L.pb l ∈ MSl P := by sorry
