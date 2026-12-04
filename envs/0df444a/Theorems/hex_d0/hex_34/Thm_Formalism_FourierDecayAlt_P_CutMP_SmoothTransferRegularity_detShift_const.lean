-- Prove2me | Theorems.hex_d0.hex_34.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_detShift_const
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.detShift_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:19:24.376979+00:00
-- url     : https://prove2.me/theorems/d0343720-a4ca-5eb2-9d69-95a02708d751
-- title:
--   Smooth Transfer Regularity: det Shift const
-- statement:
--   The Smooth Transfer Regularity construction uses the det Shift const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DeterminantShiftCoefficient.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DeterminantShiftCoefficient.lean#L85-L89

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.detShift_const {t : ℕ} (σ : Equiv.Perm (Fin t)) (i : Fin t) :
    ((if σ i = i then -C ((i : ℕ) : ℂ) else 0) : MvPolynomial (Fin 2) ℂ).IsHomogeneous 0 := by sorry
