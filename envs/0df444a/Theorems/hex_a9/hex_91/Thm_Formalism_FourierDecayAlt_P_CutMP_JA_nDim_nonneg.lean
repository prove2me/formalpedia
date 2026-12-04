-- Prove2me | Theorems.hex_a9.hex_91.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_nDim_nonneg
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.nDim_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:43:49.279161+00:00
-- url     : https://prove2.me/theorems/a991e159-d648-5965-b280-3444f7a36254
-- title:
--   JA: n Dim nonneg
-- statement:
--   The JA construction uses the n Dim nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocCC.lean#L97-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocCC.lean#L97-L97

import Definitions.hex_59.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocAlg
import Definitions.hex_a5.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocCC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP

theorem Formalism.FourierDecayAlt.P.CutMP.JA.nDim_nonneg (k r : ℕ) : 0 ≤ nDim k r := by sorry
