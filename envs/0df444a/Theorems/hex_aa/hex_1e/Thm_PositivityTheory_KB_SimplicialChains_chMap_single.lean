-- Prove2me | Theorems.hex_aa.hex_1e.Thm_PositivityTheory_KB_SimplicialChains_chMap_single
-- name    : PositivityTheory.KB.SimplicialChains.chMap_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:20:42.919802+00:00
-- url     : https://prove2.me/theorems/aa1ec011-4c7d-402f-bcf2-dec9cc97c3b0
-- title:
--   Simplicial Chains: ch Map single
-- statement:
--   The Simplicial Chains construction uses the ch Map single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L37-L39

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
variable {X Y Z : Type}

theorem PositivityTheory.KB.SimplicialChains.chMap_single (f : X → Y) (n : ℕ) (t : Fin n → X) (c : ℝ) :
    chMap f n (Finsupp.single t c) = Finsupp.single (f ∘ t) c := by sorry
