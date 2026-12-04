-- Prove2me | Theorems.hex_8a.hex_7c.Thm_Formalism_FourierDecayAlt_P_PBQ_rn_neg_eq_inv
-- name    : Formalism.FourierDecayAlt.P.PBQ.rn_neg_eq_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:49:14.759149+00:00
-- url     : https://prove2.me/theorems/8a7c76af-1e49-5987-8977-87990f95447e
-- title:
--   PBQ: rn neg eq inv
-- statement:
--   The PBQ construction uses the rn neg eq inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NegMulCCancel.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NegMulCCancel.lean#L128-L129

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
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

theorem Formalism.FourierDecayAlt.P.PBQ.rn_neg_eq_inv (x : U.RC k p ρ) : U.Rn k p ρ (-x) = (U.Rn k p ρ x)⁻¹ := by sorry
