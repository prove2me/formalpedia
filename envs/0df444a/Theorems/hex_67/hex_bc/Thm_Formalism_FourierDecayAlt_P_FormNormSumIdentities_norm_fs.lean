-- Prove2me | Theorems.hex_67.hex_bc.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_norm_fs
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.norm_fs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:26:27.51175+00:00
-- url     : https://prove2.me/theorems/67bcb1cb-6570-501f-8764-5a6b8fbb0ab4
-- title:
--   Form Norm Sum Identities: norm fs
-- statement:
--   The Form Norm Sum Identities construction uses the norm fs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L50-L55

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.norm_fs (r : ℕ) (g : ℝ) (hg : 0 < g) (b s : ℕ) (t : ℂ) :
    ‖GermFibreKernels.fs r g b s t‖ = (g / (2 * Real.pi)) ^ S6.nuBlock (r : ℤ) (b : ℤ) (s : ℤ) * ‖t‖ := by sorry
