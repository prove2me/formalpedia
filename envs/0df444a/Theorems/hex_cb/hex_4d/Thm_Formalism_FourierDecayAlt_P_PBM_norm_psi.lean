-- Prove2me | Theorems.hex_cb.hex_4d.Thm_Formalism_FourierDecayAlt_P_PBM_norm_psi
-- name    : Formalism.FourierDecayAlt.P.PBM.norm_psi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:49:21.171254+00:00
-- url     : https://prove2.me/theorems/cb4d715e-3dd8-50ed-ab4d-0570b0c28b03
-- title:
--   PBM: norm psi
-- statement:
--   The PBM construction uses the norm psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChiLIntegrable.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChiLIntegrable.lean#L52-L53

import Definitions.hex_3e.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiCStarMul
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Definitions.hex_07.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChiLIntegrable
import Theorems.hex_e9.hex_cf.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_norm_psi
import Theorems.hex_dc.hex_7b.Thm_Formalism_FourierDecayAlt_P_MeanNormSquaredBound_norm_psi
import Theorems.hex_e2.hex_e3.Thm_Formalism_FourierDecayAlt_P_SmoothnessOnGoodSet_norm_psi
import Theorems.hex_5e.hex_50.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_norm_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.PBM.norm_psi (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (g : B.Mat k r) : ‖psi k r z c g‖ = 1 := by sorry
