-- Prove2me | Theorems.hex_61.hex_0d.Thm_PositivityTheory_KB_SimplicialChains_rat_succAbove_succ
-- name    : PositivityTheory.KB.SimplicialChains.rat_succAbove_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:37:16.400881+00:00
-- url     : https://prove2.me/theorems/610dcc3f-555c-41f1-8cb9-2d732dfabb59
-- title:
--   Simplicial Chains: rat succ Above succ
-- statement:
--   The Simplicial Chains construction uses the rat succ Above succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L239-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L239-L253

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {G : Type} [Group G]

theorem PositivityTheory.KB.SimplicialChains.rat_succAbove_succ {m : ℕ} (x : Fin (m + 2) → G) (j : Fin (m + 1)) :
    rat (x ∘ j.succ.succAbove) = Fin.contractNth j (· * ·) (rat x) := by sorry
