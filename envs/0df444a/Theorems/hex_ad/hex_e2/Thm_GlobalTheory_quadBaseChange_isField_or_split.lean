-- Prove2me | Theorems.hex_ad.hex_e2.Thm_GlobalTheory_quadBaseChange_isField_or_split
-- name    : GlobalTheory.quadBaseChange_isField_or_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:49.266189+00:00
-- url     : https://prove2.me/theorems/ade26bb5-3bb2-5faa-a52c-74a8fdb7b23c
-- title:
--   Global Theory: quad Base Change is Field or split
-- statement:
--   The Global Theory construction uses the quad Base Change is Field or split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuadBaseChangeIsFieldOrSplit.lean#L152-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuadBaseChangeIsFieldOrSplit.lean#L152-L183

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermHyperbolic
import Definitions.hex_7f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuadBaseChangeIsFieldOrSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Matrix
open GlobalTheory

theorem GlobalTheory.quadBaseChange_isField_or_split :
    ∀ (F E K : Type) [Field F] [CharZero F] [Field E] [Algebra F E] [Field K] [Algebra F K] (σ : E →ₐ[F] E), Module.finrank F E = 2 → (∀ a, σ (σ a) = a) → (∃ a, σ a ≠ a) → (IsField (K ⊗[F] E) ∨ ∃ φ : K ⊗[F] E ≃+* K × K, ∀ x, φ (sigR K σ x) = (φ x).swap) ∧ ∃ (δ : K ⊗[F] E) (d : K), d ≠ 0 ∧ δ * δ = algebraMap K (K ⊗[F] E) d ∧ sigR K σ δ = -δ ∧ ∀ x : K ⊗[F] E, ∃ a b : K, x = algebraMap K (K ⊗[F] E) a + algebraMap K (K ⊗[F] E) b * δ := by sorry
