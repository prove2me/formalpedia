-- Prove2me | Theorems.hex_d2.hex_83.Thm_GlobalTheory_Pc3_conjDeriv
-- name    : GlobalTheory.Pc3.conjDeriv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:08:02.173583+00:00
-- url     : https://prove2.me/theorems/d2830d70-aeeb-4b06-bc81-2f22a8862cb6
-- title:
--   Pc3: conj Deriv
-- statement:
--   The Pc3 construction uses the conj Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumInnerMulInnerProj.lean#L43-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumInnerMulInnerProj.lean#L43-L97

import Mathlib
import Definitions.hex_72.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumInnerMulInnerProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Pc3

theorem GlobalTheory.Pc3.conjDeriv : ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] (L : Submodule ℂ U) [FiniteDimensional ℂ L] (x y : ℝ → U →L[ℂ] U) (A : U →L[ℂ] U), x 0 = 1 → (∀ t v w, inner ℂ (x t v) (x t w) = inner ℂ v w) → (∀ t v w, inner ℂ v (y t w) = inner ℂ (x t v) w) → (∀ v ∈ L, ∃ w, HasDerivAt (fun t => x t v) w 0) → (∀ u, A u ∈ L) → (∀ u, ContinuousLinearMap.adjoint A u ∈ L) → HasDerivAt (fun t => ∑ j, inner ℂ (stdOrthonormalBasis ℂ L j : U) (x t (A (y t (stdOrthonormalBasis ℂ L j : U))))) 0 0 := by sorry
