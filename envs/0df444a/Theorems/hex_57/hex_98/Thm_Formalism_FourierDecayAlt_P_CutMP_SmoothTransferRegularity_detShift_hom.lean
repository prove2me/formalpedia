-- Prove2me | Theorems.hex_57.hex_98.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_detShift_hom
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.detShift_hom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:20:24.318639+00:00
-- url     : https://prove2.me/theorems/5798d49a-a12f-55b3-b1e0-ae6552df2b58
-- title:
--   Smooth Transfer Regularity: det Shift hom
-- statement:
--   The Smooth Transfer Regularity construction uses the det Shift hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DeterminantShiftCoefficient.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DeterminantShiftCoefficient.lean#L76-L83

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.detShift_hom {t : ℕ} (M : Matrix (Fin t) (Fin t) ℂ) (σ : Equiv.Perm (Fin t)) (i : Fin t) :
    ((if σ i = i then X 0 else 0) + X 1 * C (M (σ i) i) : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := by sorry
