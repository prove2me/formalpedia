-- Prove2me | Theorems.hex_d9.hex_cd.Thm_Formalism_MainNotions_StandardLattice_log_vandermonde_variation_of_separated
-- name    : Formalism.MainNotions.StandardLattice.log_vandermonde_variation_of_separated
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:48:28.796133+00:00
-- url     : https://prove2.me/theorems/d9cd0d2c-4b97-5d47-a935-4ec446c55c9f
-- title:
--   Standard Lattice: log vandermonde variation of separated
-- statement:
--   The Standard Lattice construction uses the log vandermonde variation of separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogVandermondeVariationGeneric.lean#L64-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogVandermondeVariationGeneric.lean#L64-L152

import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_11.hex_63.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogVandermondeVariationGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset

theorem Formalism.MainNotions.StandardLattice.log_vandermonde_variation_of_separated (k : ℕ) (Δ : ℝ) (u u' : Fin k → ℝ) (h0 : 0 < Δ)
    (G0 : ∀ a b : Fin k, a.val = 0 → a < b → (k : ℝ) * (4 * Δ) ≤ u a - u b ∧ (k : ℝ) * (4 * Δ) ≤ u' a - u' b ∧
      |(u a - u b) - (u' a - u' b)| ≤ Δ)
    (G1 : ∀ a b : Fin k, 1 ≤ a.val → a < b → 3 * ((b.val : ℝ) - (a.val : ℝ)) * Δ ≤ u a - u b ∧
      3 * ((b.val : ℝ) - (a.val : ℝ)) * Δ ≤ u' a - u' b ∧ |(u a - u b) - (u' a - u' b)| ≤ 2 * Δ) :
    |Real.log (vand u) - Real.log (vand u')| ≤ 1 / 4 + 2 / 3 * k * (1 + Real.log k) := by sorry
