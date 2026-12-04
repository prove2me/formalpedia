-- Prove2me | Theorems.hex_b6.hex_ad.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_HM_herm_real
-- name    : Formalism.FourierDecayAlt.P.CutBP.TNM.HM.herm_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:56:00.978971+00:00
-- url     : https://prove2.me/theorems/b6adb327-c16f-5bc3-9b82-5929ec33ac51
-- title:
--   HM: herm real
-- statement:
--   The HM construction uses the herm real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutTypeNormMeasHM.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutTypeNormMeasHM.lean#L15-L16

import Definitions.hex_aa.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeas
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_a9.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasHM
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM Formalism.FourierDecayAlt.P.CutBP.TNM.HM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.FourierDecayAlt.P5.HerB
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutBP.TNM.HM.herm_real (x : Fin (2 * r + k + 1) → ℂ) : herm (Hpk k r) x x = ((herm (Hpk k r) x x).re : ℂ) := by sorry
