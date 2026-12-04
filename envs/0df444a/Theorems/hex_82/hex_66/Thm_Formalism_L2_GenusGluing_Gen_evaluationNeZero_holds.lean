-- Prove2me | Theorems.hex_82.hex_66.Thm_Formalism_L2_GenusGluing_Gen_evaluationNeZero_holds
-- name    : Formalism.L2.GenusGluing.Gen.evaluationNeZero_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:50:19.650489+00:00
-- url     : https://prove2.me/theorems/82665be1-9640-5e38-8a2d-992e16153820
-- title:
--   Gen: evaluation Ne Zero holds
-- statement:
--   The Gen construction uses the evaluation Ne Zero holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/EvaluationNeZeroHolds.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/EvaluationNeZeroHolds.lean#L28-L35

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_df.hex_5b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_EvaluationNeZeroHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct

theorem Formalism.L2.GenusGluing.Gen.evaluationNeZero_holds : EAtNeZero := by sorry
