-- Prove2me | Theorems.hex_7c.hex_ff.Thm_Formalism_FourierDecayAlt_P_CutEXPbSupp_row_id
-- name    : Formalism.FourierDecayAlt.P.CutEXPbSupp.row_id
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:51:25.94191+00:00
-- url     : https://prove2.me/theorems/7cfff133-cce1-5b68-8dc0-ff6a3de608d3
-- title:
--   Cut EXPb Supp: row id
-- statement:
--   The Cut EXPb Supp construction uses the row id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L102-L110

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_bd.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSuppHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXPbSupp
variable {m : ℕ}

theorem Formalism.FourierDecayAlt.P.CutEXPbSupp.row_id (μ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hμ : μᴴ * diagonal (dS m) * μ = diagonal (dS m)) (i : Fin (m + 1)) :
    ((∑ j : Fin m, ‖μ i j.castSucc‖ ^ 2 - ‖μ i (Fin.last m)‖ ^ 2 : ℝ) : ℂ) = dS m i := by sorry
