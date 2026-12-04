-- Prove2me | Theorems.hex_73.hex_32.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_detShift_aeval_monomial
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.detShift_aeval_monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:20:16.604749+00:00
-- url     : https://prove2.me/theorems/733226d9-df89-5f27-b023-8d10cc4dbb79
-- title:
--   Smooth Transfer Regularity: det Shift aeval monomial
-- statement:
--   The Smooth Transfer Regularity construction uses the det Shift aeval monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DeterminantShiftCoefficient.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DeterminantShiftCoefficient.lean#L30-L34

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_06.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DeterminantShiftCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.detShift_aeval_monomial (d : Fin 2 →₀ ℕ) (a : ℂ) :
    aeval detShiftSub (monomial d a) = Polynomial.C (a * (-1) ^ d 1) * Polynomial.X ^ d 0 := by sorry
