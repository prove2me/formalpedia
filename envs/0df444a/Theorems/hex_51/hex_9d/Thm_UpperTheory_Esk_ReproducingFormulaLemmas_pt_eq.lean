-- Prove2me | Theorems.hex_51.hex_9d.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_pt_eq
-- name    : UpperTheory.Esk.ReproducingFormulaLemmas.pt_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:06:22.818797+00:00
-- url     : https://prove2.me/theorems/519de1d9-7af3-47b4-a30c-f2dcf4608699
-- title:
--   Reproducing Formula Lemmas: pt eq
-- statement:
--   The Reproducing Formula Lemmas construction uses the pt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ExtendMatrixByIdentityAlongIndicesMul.lean#L118-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ExtendMatrixByIdentityAlongIndicesMul.lean#L118-L160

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

theorem UpperTheory.Esk.ReproducingFormulaLemmas.pt_eq (f : P → ℂ) (m : ℕ) {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ((4 * r / (1 - r ^ 2) ^ 2 : ℝ) : ℂ) * ext1 (fun w => q1 (m + 2) iP w * f w)
      (Complex.I * (1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)) =
    ((((m : ℝ) + 1) / π * r * (1 - r ^ 2) ^ m : ℝ) : ℂ) *
      (ext1 f (Complex.I * (1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)) /
        (1 - circleMap 0 r θ) ^ (m + 2)) := by sorry
