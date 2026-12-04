-- Prove2me | Theorems.hex_ba.hex_60.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_projection_hermitian_orthogonal
-- name    : Formalism.FourierDecayAlt.P.CutBP.TNM.projection_hermitian_orthogonal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:08:52.363739+00:00
-- url     : https://prove2.me/theorems/ba60c19a-8881-5a53-adc7-5e14d05a5da7
-- title:
--   TNM: projection hermitian orthogonal
-- statement:
--   The TNM construction uses the projection hermitian orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutTypeNormMeasMain.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutTypeNormMeasMain.lean#L25-L32

import Definitions.hex_0e.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasV
import Definitions.hex_6f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasMain
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_b1.hex_67.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_hzz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutBP.TNM.projection_hermitian_orthogonal (z v : Fin (2 * r + k + 1) → ℂ) (hzz : herm (Hpk k r) z z ≠ 0) :
    herm (Hpk k r) (D.prW k r z v) z = 0 := by sorry
