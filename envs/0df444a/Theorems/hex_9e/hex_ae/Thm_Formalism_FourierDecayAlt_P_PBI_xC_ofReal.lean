-- Prove2me | Theorems.hex_9e.hex_ae.Thm_Formalism_FourierDecayAlt_P_PBI_xC_ofReal
-- name    : Formalism.FourierDecayAlt.P.PBI.xC_ofReal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:19:47.999137+00:00
-- url     : https://prove2.me/theorems/9eae5134-4921-5ef1-92e4-49635d190ba8
-- title:
--   PBI: x C of Real
-- statement:
--   The PBI construction uses the x C of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdmissibleOfRange.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdmissibleOfRange.lean#L23-L25

import Definitions.hex_75.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameTransport
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_c8.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleOfRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI

theorem Formalism.FourierDecayAlt.P.PBI.xC_ofReal (P : M.Par) (ρ : M.Ty P) (y : ℝ) :
    M.xC P ρ (y : ℂ) = ((I.xpoly P.k (M.rho P ρ) y : ℝ) : ℂ) := by sorry
