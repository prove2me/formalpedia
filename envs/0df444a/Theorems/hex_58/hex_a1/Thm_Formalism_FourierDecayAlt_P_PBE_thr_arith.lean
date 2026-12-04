-- Prove2me | Theorems.hex_58.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBE_thr_arith
-- name    : Formalism.FourierDecayAlt.P.PBE.thr_arith
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:33:56.817145+00:00
-- url     : https://prove2.me/theorems/58a1730b-7a13-5e1d-9167-d0939a3dd35f
-- title:
--   PBE: thr arith
-- statement:
--   The PBE construction uses the thr arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L509-L555
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L509-L555

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Theorems.hex_20.hex_84.Thm_Formalism_FourierDecayAlt_P_Topx2_thr_arith

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.PBE.thr_arith (r X N Cb' c₃ o κ A : ℝ) (hr : 0 ≤ r) (hX : r + 1 ≤ X) (hN : 0 ≤ N) (hCb : 0 ≤ Cb')
    (ho0 : 0 ≤ o) (ho : o ≤ Cb' * N * X) (hκ0 : 0 ≤ κ) (hκ : κ ≤ Cb' * (r + 1) * o)
    (hA : (5 * Cb' + Cb' ^ 2 + 1 + |c₃|) * (r + 1) ^ 4 * (N * X ^ 2 + X ^ 3) ≤ A) :
    c₃ * (r + 1) ^ 2 * (r * X + 1) ≤ A - 2 * (r + 1) * o - 1 - (κ + 3 * (r + 1) * o) := by sorry
