-- Prove2me | Theorems.hex_d6.hex_ef.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_sum_es
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.sum_es
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:45:57.640318+00:00
-- url     : https://prove2.me/theorems/d6ef64c8-4b78-4aec-9114-087171c3d71a
-- title:
--   A: sum es
-- statement:
--   The A construction uses the sum es property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MatExtMulVec.lean#L106-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MatExtMulVec.lean#L106-L122

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.sum_es (x : Fin (2 * r + k + 1) → ℂ) (hx : ∀ i : Fin (2 * r + k + 1), i.val ≤ r + k → x i = 0) :
    x = ∑ a : Fin r, x (esI k r a) • es k r a := by sorry
