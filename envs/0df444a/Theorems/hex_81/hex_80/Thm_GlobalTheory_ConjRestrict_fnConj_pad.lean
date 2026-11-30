-- Prove2me | Theorems.hex_81.hex_80.Thm_GlobalTheory_ConjRestrict_fnConj_pad
-- name    : GlobalTheory.ConjRestrict.fnConj_pad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:32:38.811327+00:00
-- url     : https://prove2.me/theorems/8180f4a3-2b20-52fa-bce0-0d0ef672bf14
-- title:
--   Conj Restrict: fn Conj pad
-- statement:
--   The Conj Restrict construction uses the fn Conj pad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorConjugateTangentSpacePadZeroColumns.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorConjugateTangentSpacePadZeroColumns.lean#L77-L84

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_37.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorConjugateTangentSpacePadZeroColumns
import Theorems.hex_1f.hex_8d.Thm_GlobalTheory_GalTheta_IsTr_pad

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
open GlobalTheory GlobalTheory.ConjRestrict

theorem GlobalTheory.ConjRestrict.fnConj_pad : ∀ (D : D7) (N N' m : ℕ) (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) (G : VC D (N + m) N' → ℂ), Differentiable ℂ G → fnConj D M ρ (fun z : VC D N N' => G (pad D m z)) = fun z => fnConj D M ρ G (pad D m z) := by sorry
