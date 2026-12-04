-- Prove2me | Theorems.hex_91.hex_cb.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_dLR_const
-- name    : Formalism.FourierDecayAlt.P.CutMP.ER.dLR_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:33:47.843144+00:00
-- url     : https://prove2.me/theorems/91cb9e8c-c65f-5f1a-8e94-bd24a3b84104
-- title:
--   ER: d LR const
-- statement:
--   The ER construction uses the d LR const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCap.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCap.lean#L29-L36

import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Definitions.hex_7e.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.ER.dLR_const (a : E) (u v : List (B.Mat k r)) :
    B.dLR u v (fun _ => a) = (fun _ => a) ∨ B.dLR u v (fun _ => a) = (fun _ => (0 : E)) := by sorry
