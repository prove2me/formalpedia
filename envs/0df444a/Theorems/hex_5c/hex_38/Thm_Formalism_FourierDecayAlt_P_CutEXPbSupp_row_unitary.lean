-- Prove2me | Theorems.hex_5c.hex_38.Thm_Formalism_FourierDecayAlt_P_CutEXPbSupp_row_unitary
-- name    : Formalism.FourierDecayAlt.P.CutEXPbSupp.row_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:06:54.721151+00:00
-- url     : https://prove2.me/theorems/5c380956-3273-5749-b903-5371cbbab007
-- title:
--   Cut EXPb Supp: row unitary
-- statement:
--   The Cut EXPb Supp construction uses the row unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L82-L92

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

theorem Formalism.FourierDecayAlt.P.CutEXPbSupp.row_unitary (μ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hμ : μᴴ * diagonal (dS m) * μ = diagonal (dS m)) :
    μ * diagonal (dS m) * μᴴ = diagonal (dS m) := by sorry
