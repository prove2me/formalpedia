-- Prove2me | Theorems.hex_7a.hex_11.Thm_Formalism_MainNotions_StandardLattice_harmonic_gap_sum_le
-- name    : Formalism.MainNotions.StandardLattice.harmonic_gap_sum_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:48:28.72906+00:00
-- url     : https://prove2.me/theorems/7a113526-1e3f-585e-8492-f45945fde1f2
-- title:
--   Standard Lattice: harmonic gap sum le
-- statement:
--   The Standard Lattice construction uses the harmonic gap sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogVandermondeVariationGeneric.lean#L31-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogVandermondeVariationGeneric.lean#L31-L62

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

theorem Formalism.MainNotions.StandardLattice.harmonic_gap_sum_le (k : ℕ) (a : Fin k) :
    ∑ b ∈ univ.filter (fun b : Fin k => a < b), (1 : ℝ) / ((b.val : ℝ) - (a.val : ℝ)) ≤ 1 + Real.log k := by sorry
