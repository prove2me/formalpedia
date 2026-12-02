-- Prove2me | Theorems.hex_80.hex_cc.Thm_GlobalTheory_locNormInter
-- name    : GlobalTheory.locNormInter
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:36:46.68395+00:00
-- url     : https://prove2.me/theorems/80ccfbe3-725a-5478-b7cc-aa5901693722
-- title:
--   Global Theory: loc Norm Inter
-- statement:
--   The Global Theory construction uses the loc Norm Inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalNormalisationIntertwinerPrimeIndex.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalNormalisationIntertwinerPrimeIndex.lean#L7-L7

import Mathlib
import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalisationIntertwinerPrimeIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.locNormInter : Formalism.L2.AlgTh.LocNormInter := by sorry
