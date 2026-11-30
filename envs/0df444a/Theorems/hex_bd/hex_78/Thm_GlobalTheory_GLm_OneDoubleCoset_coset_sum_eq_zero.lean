-- Prove2me | Theorems.hex_bd.hex_78.Thm_GlobalTheory_GLm_OneDoubleCoset_coset_sum_eq_zero
-- name    : GlobalTheory.GLm.OneDoubleCoset.coset_sum_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:27:25.104714+00:00
-- url     : https://prove2.me/theorems/bd7856d0-268e-5e34-b8ec-3252277c32c5
-- title:
--   One Double Coset: coset sum eq zero
-- statement:
--   The One Double Coset construction uses the coset sum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotypicTraceEqOfOneDoubleCoset.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotypicTraceEqOfOneDoubleCoset.lean#L23-L47

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.OneDoubleCoset
variable {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.GLm.OneDoubleCoset.coset_sum_eq_zero (K : Subgroup G) (l : K →* ℂˣ) {φ : G → ℂ} (hφ : IsClass φ) (h : G)
    (a₀ a₁ : K) (e : (a₁ : G) = h⁻¹ * a₀ * h) (ne : l a₁ ≠ l a₀) :
    ∑ a : K, (((l a)⁻¹ : ℂˣ) : ℂ) * φ (a * h) = 0 := by sorry
