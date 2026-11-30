-- Prove2me | Theorems.hex_52.hex_9b.Thm_Formalism_FourierDecayAlt_P_PBI_sqrt_div_mul_eq_sqrt_mul
-- name    : Formalism.FourierDecayAlt.P.PBI.sqrt_div_mul_eq_sqrt_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:00:35.632309+00:00
-- url     : https://prove2.me/theorems/529b3a9a-e8a6-5dad-9c73-d5db657ad91d
-- title:
--   PBI: sqrt div mul eq sqrt mul
-- statement:
--   The PBI construction uses the sqrt div mul eq sqrt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SqrtDivMulEqSqrtMul.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SqrtDivMulEqSqrtMul.lean#L62-L66

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)

theorem Formalism.FourierDecayAlt.P.PBI.sqrt_div_mul_eq_sqrt_mul (hT : 0 < T) (hT' : 0 < T') : Real.sqrt (T / T') * T' = Real.sqrt (T * T') := by sorry
