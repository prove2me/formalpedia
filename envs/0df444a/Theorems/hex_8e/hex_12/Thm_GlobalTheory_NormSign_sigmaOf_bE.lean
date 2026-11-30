-- Prove2me | Theorems.hex_8e.hex_12.Thm_GlobalTheory_NormSign_sigmaOf_bE
-- name    : GlobalTheory.NormSign.sigmaOf_bE
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:07:23.769893+00:00
-- url     : https://prove2.me/theorems/8e12df3e-126d-5bf5-b639-f03c9cb0f60b
-- title:
--   Norm Sign: sigma Of b E
-- statement:
--   The Norm Sign construction uses the sigma Of b E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L216-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L216-L221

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

theorem GlobalTheory.NormSign.sigmaOf_bE {R : Ranks} (H : Host R) (g : R.GG) :
    H.sigmaOf g (H.sqd) = ((g.1.2 : ℤ) : H.E) * H.sqd := by sorry
