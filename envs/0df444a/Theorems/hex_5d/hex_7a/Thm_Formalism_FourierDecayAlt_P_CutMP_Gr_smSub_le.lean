-- Prove2me | Theorems.hex_5d.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gr_smSub_le
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gr.smSub_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:14:36.273371+00:00
-- url     : https://prove2.me/theorems/5d7a9df5-9913-5bb6-b8d1-bfc7138592fb
-- title:
--   Gr: sm Sub le
-- statement:
--   The Gr construction uses the sm Sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGraded.lean#L25-L29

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

theorem Formalism.FourierDecayAlt.P.CutMP.Gr.smSub_le (m : ℕ∞) : MA.smSub r TT ≤ smSubM r TT m := by sorry
