-- Prove2me | Theorems.hex_9b.hex_4e.Thm_Formalism_FourierDecayAlt_P_PBQ_cont_kap
-- name    : Formalism.FourierDecayAlt.P.PBQ.cont_kap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:50:20.170433+00:00
-- url     : https://prove2.me/theorems/9b4ef82b-4d12-5d0a-8aee-ccc291b36879
-- title:
--   PBQ: cont kap
-- statement:
--   The PBQ construction uses the cont kap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NegMulCCancel.lean#L77-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NegMulCCancel.lean#L77-L92

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
import Theorems.hex_e7.hex_07.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_cont_kap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsS
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsRC
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsRC2

theorem Formalism.FourierDecayAlt.P.PBQ.cont_kap (c1 : Matrix (Fin (2 * ρ + k + 1)) (Fin p) ℂ) :
    Continuous (fun c : Fin (2 * ρ + k + 1) → Fin p → ℂ => StabilizerDisintegration.HC.kap c1 (Matrix.of c)) := by sorry
