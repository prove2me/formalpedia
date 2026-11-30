-- Prove2me | Theorems.hex_92.hex_96.Thm_Formalism_FourierDecayAlt_P_PBI_kap_Pm_mul
-- name    : Formalism.FourierDecayAlt.P.PBI.kap_Pm_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:06:11.535156+00:00
-- url     : https://prove2.me/theorems/9296e21f-b8cc-5ace-8ab1-6ea85c7847be
-- title:
--   PBI: kap Pm mul
-- statement:
--   The PBI construction uses the kap Pm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SqrtDivMulEqSqrtMul.lean#L145-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SqrtDivMulEqSqrtMul.lean#L145-L151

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

theorem Formalism.FourierDecayAlt.P.PBI.kap_Pm_mul (hdet : Zm.det ≠ 0) (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (b : Fin (r + 1)) :
    ∑ d, conj (kap Zm d) * (Pm Zm * X) d b = 0 := by sorry
