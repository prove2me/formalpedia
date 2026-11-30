-- Prove2me | Theorems.hex_96.hex_32.Thm_Formalism_FourierDecayAlt_P_PBI_Mf_last
-- name    : Formalism.FourierDecayAlt.P.PBI.Mf_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:57:04.133241+00:00
-- url     : https://prove2.me/theorems/9632efa3-260f-5ce4-a137-a07e2e538bf1
-- title:
--   PBI: Mf last
-- statement:
--   The PBI construction uses the Mf last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SqrtDivMulEqSqrtMul.lean#L248-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SqrtDivMulEqSqrtMul.lean#L248-L260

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

theorem Formalism.FourierDecayAlt.P.PBI.Mf_last (hdet : Zm.det ≠ 0) (b : Fin (r + 1)) : Mf T T' Zm (Fin.last r) b = 0 := by sorry
