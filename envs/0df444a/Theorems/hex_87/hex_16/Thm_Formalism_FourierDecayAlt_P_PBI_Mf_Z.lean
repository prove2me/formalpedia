-- Prove2me | Theorems.hex_87.hex_16.Thm_Formalism_FourierDecayAlt_P_PBI_Mf_Z
-- name    : Formalism.FourierDecayAlt.P.PBI.Mf_Z
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:57:02.489052+00:00
-- url     : https://prove2.me/theorems/8716a338-8f11-5ad2-9423-f8e37740af08
-- title:
--   PBI: Mf Z
-- statement:
--   The PBI construction uses the Mf Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SqrtDivMulEqSqrtMul.lean#L262-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SqrtDivMulEqSqrtMul.lean#L262-L274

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

theorem Formalism.FourierDecayAlt.P.PBI.Mf_Z (hdet : Zm.det ≠ 0) (b c : Fin (r + 1)) :
    ∑ a : Fin r, Mf T T' Zm a.castSucc b * conj (Zm a.castSucc c) = Km T T' Zm c b := by sorry
