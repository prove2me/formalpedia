-- Prove2me | Theorems.hex_7b.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gr_smSubM_top
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gr.smSubM_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:33.240532+00:00
-- url     : https://prove2.me/theorems/7bd4fe74-5109-50b6-ae8f-c3411bd0f897
-- title:
--   Gr: sm Sub M top
-- statement:
--   The Gr construction uses the sm Sub M top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L23-L23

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
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.CutMP.Gr.smSubM_top : smSubM r TT ⊤ = MA.smSub r TT := by sorry
