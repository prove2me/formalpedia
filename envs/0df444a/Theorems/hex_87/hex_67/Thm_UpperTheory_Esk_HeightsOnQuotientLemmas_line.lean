-- Prove2me | Theorems.hex_87.hex_67.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_line
-- name    : UpperTheory.Esk.HeightsOnQuotientLemmas.line
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:11:04.888847+00:00
-- url     : https://prove2.me/theorems/876701e0-a65c-5351-99b7-5c8cf20a7c69
-- title:
--   Heights On Quotient Lemmas: line
-- statement:
--   The Heights On Quotient Lemmas construction uses the line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L241-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L241-L263

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.HeightsOnQuotientLemmas.line {s0 s : Fin 2 → F} (h0 : s0 ≠ 0) (hs : s ≠ 0) (hd : s0 0 * s 1 - s0 1 * s 0 = 0) :
    ∃ c : F, c ≠ 0 ∧ s = c • s0 := by sorry
