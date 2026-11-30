-- Prove2me | Theorems.hex_a3.hex_55.Thm_UpperTheory_Esk_ImaginaryPartBound_no_eig
-- name    : UpperTheory.Esk.ImaginaryPartBound.no_eig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:12:23.790248+00:00
-- url     : https://prove2.me/theorems/a3556018-094c-5cee-8a6e-1173191a84c3
-- title:
--   Imaginary Part Bound: no eig
-- statement:
--   The Imaginary Part Bound construction uses the no eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L50-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L50-L76

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk

theorem UpperTheory.Esk.ImaginaryPartBound.no_eig {F : Type} [Field F] {I : Type} (σ : I → F →+* ℝ) (v : I) (γ : GL (Fin 2) F)
    (h : σ v γ.val.trace ^ 2 < 4 * σ v γ.val.det) (s : Fin 2 → F) (hs : s ≠ 0) (c : F) : s ᵥ* γ.val ≠ c • s := by sorry
