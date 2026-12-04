-- Prove2me | Theorems.hex_57.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gr_jetAgree_of_local
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gr.jetAgree_of_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:22:03.20345+00:00
-- url     : https://prove2.me/theorems/575e9448-8c2f-58e6-9066-a269193b7fa1
-- title:
--   Gr: jet Agree of local
-- statement:
--   The Gr construction uses the jet Agree of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L103-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L103-L109

import Definitions.hex_32.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFFName
import Definitions.hex_b8.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory NumberField
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gr
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gr.jetAgree_of_local (h : JetLocal) : JetAgree := by sorry
