-- Prove2me | Theorems.hex_8c.hex_61.Thm_GlobalTheory_ThetaSpan_sum_translate
-- name    : GlobalTheory.ThetaSpan.sum_translate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:06:22.22913+00:00
-- url     : https://prove2.me/theorems/8c61c11a-fa74-56b0-8735-8b399dac68ea
-- title:
--   Theta Span: sum translate
-- statement:
--   The Theta Span construction uses the sum translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaSpanRationalTranslatesVacuum.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaSpanRationalTranslatesVacuum.lean#L20-L30

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_06.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExist
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaSpan
open GlobalTheory.TripleIntertwiner
variable {V : Type*} [AddCommGroup V] {F : Type} [AddCommGroup F] [Module ℂ F]

theorem GlobalTheory.ThetaSpan.sum_translate {M : Type} [AddCommMonoid M] {A₀ A : AddSubgroup V} [Fintype (A ⧸ A₀.addSubgroupOf A)]
    (g : V → M) (hg : ∀ x ∈ A, ∀ l ∈ A, l ∈ A₀ → g (x + l) = g x) {a : V} (ha : a ∈ A) :
    ∑ q : A ⧸ A₀.addSubgroupOf A, g (a + rep q) = ∑ q : A ⧸ A₀.addSubgroupOf A, g (rep q) := by sorry
