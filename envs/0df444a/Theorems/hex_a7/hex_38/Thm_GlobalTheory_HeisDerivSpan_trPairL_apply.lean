-- Prove2me | Theorems.hex_a7.hex_38.Thm_GlobalTheory_HeisDerivSpan_trPairL_apply
-- name    : GlobalTheory.HeisDerivSpan.trPairL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:48:33.689255+00:00
-- url     : https://prove2.me/theorems/a738756d-9d02-5fc9-b325-bbbff37e943c
-- title:
--   Heis Deriv Span: tr Pair L apply
-- statement:
--   The Heis Deriv Span construction uses the tr Pair L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergLineDerivativeFiniteSpan.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergLineDerivativeFiniteSpan.lean#L24-L26

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolActs
import Definitions.hex_f4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchSchwartzDerivativeHeisenbergLine
import Definitions.hex_a2.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergLineDerivativeFormula
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergLineDerivativeFiniteSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ArchUniq
open scoped SchwartzMap Classical
noncomputable section
open GlobalTheory GlobalTheory.HeisDerivSpan
open GlobalTheory.HeisDeriv
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HeisDerivSpan.trPairL_apply {κ : Type} [Fintype κ] (z w : κ → mixedEmbedding.mixedSpace F) :
    trPairL z w = Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (∑ i, z i * w i) := by sorry
