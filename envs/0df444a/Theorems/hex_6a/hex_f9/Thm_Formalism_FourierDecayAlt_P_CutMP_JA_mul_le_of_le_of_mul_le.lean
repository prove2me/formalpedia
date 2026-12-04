-- Prove2me | Theorems.hex_6a.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_mul_le_of_le_of_mul_le
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.mul_le_of_le_of_mul_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:52:52.85462+00:00
-- url     : https://prove2.me/theorems/6af9cc2a-1f6b-5f0d-991a-ae4dfee94964
-- title:
--   JA: mul le of le of mul le
-- statement:
--   The JA construction uses the mul le of le of mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocCC.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocCC.lean#L102-L103

import Definitions.hex_59.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocAlg
import Definitions.hex_a5.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocCC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP

theorem Formalism.FourierDecayAlt.P.CutMP.JA.mul_le_of_le_of_mul_le {a b x B : ℝ} (h : a ≤ b) (hx : 0 ≤ x) (hB : b * x ≤ B) : a * x ≤ B := by sorry
