-- Prove2me | Theorems.hex_b9.hex_bd.Thm_GlobalTheory_SiegelSet_Model_exists_cuspidal_ne_zero
-- name    : GlobalTheory.SiegelSet.Model.exists_cuspidal_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:21:06.960803+00:00
-- url     : https://prove2.me/theorems/b9bd3e77-e409-536d-ae6f-dce2ff4a8726
-- title:
--   Model: exists cuspidal ne zero
-- statement:
--   The Model construction uses the exists cuspidal ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCuspidalNeZero.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsCuspidalNeZero.lean#L40-L43

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_b2.hex_67.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCuspidalNeZero_8aff89994d7c1409
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.SiegelSet GlobalTheory.SiegelSet.Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}

theorem GlobalTheory.SiegelSet.Model.exists_cuspidal_ne_zero (h : IsCMExt F E σ) : ∃ φ : GAd σ (1 : Matrix (Fin n) (Fin n) E) → ℂ,
    φ ≠ 0 ∧ IsSmoothModerate σ _ φ ∧ IsCuspidal σ _ φ := by sorry
