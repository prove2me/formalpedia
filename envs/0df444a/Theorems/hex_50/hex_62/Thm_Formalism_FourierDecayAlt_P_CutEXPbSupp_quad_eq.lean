-- Prove2me | Theorems.hex_50.hex_62.Thm_Formalism_FourierDecayAlt_P_CutEXPbSupp_quad_eq
-- name    : Formalism.FourierDecayAlt.P.CutEXPbSupp.quad_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:52:29.320182+00:00
-- url     : https://prove2.me/theorems/5062b419-00c2-51c2-9877-cc55615305d5
-- title:
--   Cut EXPb Supp: quad eq
-- statement:
--   The Cut EXPb Supp construction uses the quad eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L73-L75

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_bd.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSuppHyp
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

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

theorem Formalism.FourierDecayAlt.P.CutEXPbSupp.quad_eq (v w : Fin (m + 1) → ℂ) :
    star w ⬝ᵥ (diagonal (dS m) *ᵥ v) = ∑ i, star (w i) * dS m i * v i := by sorry
