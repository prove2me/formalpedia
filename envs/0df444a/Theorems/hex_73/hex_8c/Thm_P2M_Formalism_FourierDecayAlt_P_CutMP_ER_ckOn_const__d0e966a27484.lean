-- Prove2me | Theorems.hex_73.hex_8c.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_ER_ckOn_const__d0e966a27484
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_ER_ckOn_const__d0e966a27484
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:25:23.242157+00:00
-- url     : https://prove2.me/theorems/738cf46d-0457-5802-8fa3-232557ea7333
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP ER ck On const  d0e966a27484: P2 M Formalism Fourier Decay Alt P Cut MP ER ck On const  d0e966a27484
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP ER ck On const  d0e966a27484 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP ER ck On const  d0e966a27484 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCap.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCap.lean#L41-L43

import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Definitions.hex_7e.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCap
import Theorems.hex_b3.hex_96.Thm_P2M_Formalism_FourierDecayAlt_P_ListSumSplittings_ckOn_const__e377d3c1ddb7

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_ER_ckOn_const__d0e966a27484 {m : ℕ∞} {UU : Set (B.Mat k r)} (a : E) : B.CkOn m UU (fun _ => a) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«ER».«ckOn_const'» := P2M_Formalism_FourierDecayAlt_P_CutMP_ER_ckOn_const__d0e966a27484
