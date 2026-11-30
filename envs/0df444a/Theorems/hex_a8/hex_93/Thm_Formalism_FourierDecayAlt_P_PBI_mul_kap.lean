-- Prove2me | Theorems.hex_a8.hex_93.Thm_Formalism_FourierDecayAlt_P_PBI_mul_kap
-- name    : Formalism.FourierDecayAlt.P.PBI.mul_kap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:37:24.545059+00:00
-- url     : https://prove2.me/theorems/a8931d33-ad66-5d8f-b12c-472ec924a281
-- title:
--   PBI: mul kap
-- statement:
--   The PBI construction uses the mul kap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SqrtDivMulEqSqrtMul.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SqrtDivMulEqSqrtMul.lean#L14-L19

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

theorem Formalism.FourierDecayAlt.P.PBI.mul_kap (a : Fin (r + 1)) : ∑ b, Zm a b * kap Zm b = if a = Fin.last r then Zm.det else 0 := by sorry
