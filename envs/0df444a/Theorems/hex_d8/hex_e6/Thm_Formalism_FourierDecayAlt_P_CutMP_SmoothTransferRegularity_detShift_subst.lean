-- Prove2me | Theorems.hex_d8.hex_e6.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_detShift_subst
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.detShift_subst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:19:44.489302+00:00
-- url     : https://prove2.me/theorems/d8e6b486-e2bb-5651-95d4-efb2970194b8
-- title:
--   Smooth Transfer Regularity: det Shift subst
-- statement:
--   The Smooth Transfer Regularity construction uses the det Shift subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DeterminantShiftCoefficient.lean#L91-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DeterminantShiftCoefficient.lean#L91-L103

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.detShift_subst {t : ℕ} (M : Matrix (Fin t) (Fin t) ℂ) :
    aeval detShiftSub (∑ σ : Equiv.Perm (Fin t), ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 2) ℂ) *
      ∏ i : Fin t, ((if σ i = i then X 0 else 0) + X 1 * C (M (σ i) i))) = M.charpoly := by sorry
