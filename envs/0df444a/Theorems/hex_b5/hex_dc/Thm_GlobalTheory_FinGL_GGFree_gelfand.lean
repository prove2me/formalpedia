-- Prove2me | Theorems.hex_b5.hex_dc.Thm_GlobalTheory_FinGL_GGFree_gelfand
-- name    : GlobalTheory.FinGL.GGFree.gelfand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:13:37.691385+00:00
-- url     : https://prove2.me/theorems/b5dc7648-4587-52b6-80fa-79680970df41
-- title:
--   GGFree: gelfand
-- statement:
--   The GGFree construction uses the gelfand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L124-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L124-L178

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.GGFree
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (τ : Representation ℂ G V) (U : Subgroup G) [Fintype U] (χ : G → ℂ)

theorem GlobalTheory.FinGL.GGFree.gelfand [FiniteDimensional ℂ V] (hτ : τ.IsIrreducible) (h1 : χ 1 = 1)
    (hmul : ∀ u ∈ U, ∀ u' ∈ U, χ (u * u') = χ u * χ u')
    (σ : G → G) (σmul : ∀ x y, σ (x * y) = σ y * σ x) (σσ : ∀ x, σ (σ x) = x)
    (σU : ∀ u ∈ U, σ u ∈ U) (σχ : ∀ u ∈ U, χ (σ u) = χ u)
    (hB : ∀ g, ∃ u ∈ U, ∃ u' ∈ U, ∃ n, g = u * n * u' ∧
      ((∀ a ∈ U, ∀ b ∈ U, a * n = n * b → χ a = χ b) → σ n = n)) :
    finrank ℂ (eig τ U χ) ≤ 1 := by sorry
