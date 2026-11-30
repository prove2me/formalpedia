-- Prove2me | Theorems.hex_65.hex_89.Thm_GlobalTheory_GalThetaSign_cj_top_sign
-- name    : GlobalTheory.GalThetaSign.cj_top_sign
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:40:29.921647+00:00
-- url     : https://prove2.me/theorems/6589c030-21e1-52c3-830e-6b1ab432be1a
-- title:
--   Gal Theta Sign: cj top sign
-- statement:
--   The Gal Theta Sign construction uses the cj top sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaOddPrimePhaseConjInvariant.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaOddPrimePhaseConjInvariant.lean#L57-L66

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOddPrimePhaseConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.GalThetaSign

theorem GlobalTheory.GalThetaSign.cj_top_sign (σ : (⊤ : IntermediateField ℚ ℂ) →ₐ[ℚ] ℂ) (m : ℤ) :
    cj ⊤ σ ((-1 : ℂ) ^ m) = (-1 : ℂ) ^ m := by sorry
