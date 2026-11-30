-- Prove2me | Theorems.hex_61.hex_56.Thm_GlobalTheory_rational_eigen_image_span
-- name    : GlobalTheory.rational_eigen_image_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:54.525151+00:00
-- url     : https://prove2.me/theorems/61567857-2fdf-475d-8529-47e4de89503e
-- title:
--   Global Theory: rational eigen image span
-- statement:
--   The Global Theory construction uses the rational eigen image span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalMatrixEigenspaceImageSpannedRational.lean#L40-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalMatrixEigenspaceImageSpannedRational.lean#L40-L86

import Mathlib
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentIdealSmulMemSpanRational
import Definitions.hex_e3.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixEigenspaceImageSpannedRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField

theorem GlobalTheory.rational_eigen_image_span : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n : ℕ) (ι : Type) (A : ι → Matrix (Fin n) (Fin n) K) (lam : ι → K) (e : Matrix (Fin n) (Fin n) K), (∀ y : Fin n → L, (∀ p, ((A p).map (algebraMap K L)).mulVec y = algebraMap K L (lam p) • y) ↔ y ∈ Submodule.span L ((fun x i => algebraMap K L (x i)) '' {x : Fin n → K | ∀ p, (A p).mulVec x = lam p • x})) ∧ ∀ y : Fin n → L, y ∈ LinearMap.range (e.map (algebraMap K L)).mulVecLin ↔ y ∈ Submodule.span L ((fun x i => algebraMap K L (x i)) '' (LinearMap.range e.mulVecLin : Set (Fin n → K))) := by sorry
