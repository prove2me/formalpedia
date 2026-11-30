-- Prove2me | Theorems.hex_8a.hex_ad.Thm_Formalism_FourierDecayAlt_P_poisson_joint_first_reduction
-- name    : Formalism.FourierDecayAlt.P.poisson_joint_first_reduction
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:34:03.975465+00:00
-- url     : https://prove2.me/theorems/8aad1a28-3383-47fb-95e2-bb6e77e24fed
-- title:
--   P: poisson joint first reduction
-- statement:
--   The P construction uses the poisson joint first reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PoissonJointFirstReduction.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PoissonJointFirstReduction.lean#L41-L48

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J
open MeasureTheory Formalism.H
open scoped FourierTransform ComplexConjugate nonZeroDivisors
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.poisson_joint_first_reduction : Formalism.FourierDecayAlt.J.PoissonJointTA := by sorry
