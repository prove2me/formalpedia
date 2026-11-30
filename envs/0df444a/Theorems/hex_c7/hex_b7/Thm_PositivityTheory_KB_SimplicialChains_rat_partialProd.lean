-- Prove2me | Theorems.hex_c7.hex_b7.Thm_PositivityTheory_KB_SimplicialChains_rat_partialProd
-- name    : PositivityTheory.KB.SimplicialChains.rat_partialProd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:36:48.694195+00:00
-- url     : https://prove2.me/theorems/c7b76aa8-476c-4fa2-88a3-0bf1c7f35650
-- title:
--   Simplicial Chains: rat partial Prod
-- statement:
--   The Simplicial Chains construction uses the rat partial Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L197-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L197-L199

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

theorem PositivityTheory.KB.SimplicialChains.rat_partialProd {n : ℕ} (g : Fin n → G) : rat (Fin.partialProd g) = g := by sorry
