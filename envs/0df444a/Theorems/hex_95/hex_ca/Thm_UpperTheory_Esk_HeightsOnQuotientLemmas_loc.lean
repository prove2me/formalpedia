-- Prove2me | Theorems.hex_95.hex_ca.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_loc
-- name    : UpperTheory.Esk.HeightsOnQuotientLemmas.loc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:11:32.609175+00:00
-- url     : https://prove2.me/theorems/95ca179c-aa6c-4f47-80ca-0c806587024d
-- title:
--   Heights On Quotient Lemmas: loc
-- statement:
--   The Heights On Quotient Lemmas construction uses the loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L112-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L112-L128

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

theorem UpperTheory.Esk.HeightsOnQuotientLemmas.loc (a b a' b' : ℝ) (z : P) (hw : (a : ℂ) * z.1 + b ≠ 0) (hw' : (a' : ℂ) * z.1 + b' ≠ 0) :
    |z.1.im| / ‖(a : ℂ) * z.1 + b‖ ^ 2 * (|z.1.im| / ‖(a' : ℂ) * z.1 + b'‖ ^ 2) * (a * b' - b * a') ^ 2 ≤ 1 := by sorry
