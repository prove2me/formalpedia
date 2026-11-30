-- Prove2me | Theorems.hex_8b.hex_54.Thm_Formalism_FourierDecayAlt_P_reductionOnto_statement
-- name    : Formalism.FourierDecayAlt.P.reductionOnto_statement
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:33:41.871964+00:00
-- url     : https://prove2.me/theorems/8b544f86-f606-5e77-a8e4-a1bee1b3252f
-- title:
--   P: reduction Onto statement
-- statement:
--   The P construction uses the reduction Onto statement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReductionSurjective.lean#L438-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReductionSurjective.lean#L438-L440

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_40.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReductionSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.S3 Formalism.FourierDecayAlt.P.S3x2

theorem Formalism.FourierDecayAlt.P.reductionOnto_statement : Formalism.FourierDecayAlt.S3.ReductionOnto := by sorry
