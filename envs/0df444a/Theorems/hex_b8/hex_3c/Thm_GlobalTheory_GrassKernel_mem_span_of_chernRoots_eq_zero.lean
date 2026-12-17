-- Prove2me | Theorems.hex_b8.hex_3c.Thm_GlobalTheory_GrassKernel_mem_span_of_chernRoots_eq_zero
-- name    : GlobalTheory.GrassKernel.mem_span_of_chernRoots_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:43:32.511486+00:00
-- url     : https://prove2.me/theorems/b83c8c20-4bf8-5393-9052-128407777ab8
-- title:
--   Grass Kernel: mem span of chern Roots eq zero
-- statement:
--   The Grass Kernel construction uses the mem span of chern Roots eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSpanOfChernClassesOfRootsEqZero.lean#L118-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSpanOfChernClassesOfRootsEqZero.lean#L118-L127

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_fc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPolyChernRoots
import Definitions.hex_87.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfChernClassesOfRootsEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GrassKernel
variable {ι : Type} (m : ι → ℕ)

theorem GlobalTheory.GrassKernel.mem_span_of_chernRoots_eq_zero : ∀ {ι : Type} [Fintype ι] (m : ι → ℕ) (Q : MvPolynomial (ι × ℕ) ℝ),
    chernRoots m Q = 0 → Q ∈ Ideal.span ((Set.range fun τ : ι => (X (τ, 0) - 1 : MvPolynomial (ι × ℕ) ℝ)) ∪
      {P | ∃ (τ : ι) (k : ℕ), m τ < k ∧ P = X (τ, k)}) := by sorry
