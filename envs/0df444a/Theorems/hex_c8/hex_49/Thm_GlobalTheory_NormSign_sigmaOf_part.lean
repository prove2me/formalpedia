-- Prove2me | Theorems.hex_c8.hex_49.Thm_GlobalTheory_NormSign_sigmaOf_part
-- name    : GlobalTheory.NormSign.sigmaOf_part
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:07:24.683876+00:00
-- url     : https://prove2.me/theorems/c8493258-2932-5c21-85eb-ab3407f6032d
-- title:
--   Norm Sign: sigma Of part
-- statement:
--   The Norm Sign construction uses the sigma Of part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L184-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L184-L190

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign

theorem GlobalTheory.NormSign.sigmaOf_part {R : Ranks} (H : Host R) (t : H.E) (g : R.GG) (u : G0) :
    H.sigmaOf g (part H t u) = part H t (g.1 * u) := by sorry
