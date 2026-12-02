-- Prove2me | Theorems.hex_d8.hex_7b.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_at_i
-- name    : UpperTheory.Esk.ReproducingFormulaLemmas.at_i
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:06:22.478034+00:00
-- url     : https://prove2.me/theorems/d87b3ca9-abb3-533f-9c79-1ddfbcfbc5db
-- title:
--   Reproducing Formula Lemmas: at i
-- statement:
--   The Reproducing Formula Lemmas construction uses the at i property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ExtendMatrixByIdentityAlongIndicesMul.lean#L198-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ExtendMatrixByIdentityAlongIndicesMul.lean#L198-L263

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_31.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Real
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingFormulaLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.ReproducingFormulaLemmas.at_i (B1b' : B1b) (B1c' : B1c) (B2' : B2) (B6' : B6) {k : ℕ} (hk : 4 ≤ k) {f : P → ℂ}
    (hf : Hol1 f) {C : ℝ} (hC : ∀ z : P, ‖f z‖ * |z.1.im| ^ ((k : ℝ) / 2) ≤ C) :
    ∫ w, q1 k iP w * f w = f iP := by sorry
