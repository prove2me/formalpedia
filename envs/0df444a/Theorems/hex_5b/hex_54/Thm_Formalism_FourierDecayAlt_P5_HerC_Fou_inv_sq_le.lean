-- Prove2me | Theorems.hex_5b.hex_54.Thm_Formalism_FourierDecayAlt_P5_HerC_Fou_inv_sq_le
-- name    : Formalism.FourierDecayAlt.P5.HerC.Fou.inv_sq_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T04:18:39.894921+00:00
-- url     : https://prove2.me/theorems/5b54c2bf-d644-428f-8051-b47ca38e1dfe
-- title:
--   Fou: inv sq le
-- statement:
--   The Fou construction uses the inv sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothDecayOfWeighted.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothDecayOfWeighted.lean#L37-L48

import Definitions.hex_d1.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormIteratedFDerivWithinInvOneLe
import Definitions.hex_d1.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothDecayOfWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped Nat
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerC Formalism.FourierDecayAlt.P5.HerC.Fou
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem Formalism.FourierDecayAlt.P5.HerC.Fou.inv_sq_le (x : V) : (1 + ‖x‖ ^ 2)⁻¹ * (1 + ‖x‖ ^ 2)⁻¹ ≤ 4 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by sorry
