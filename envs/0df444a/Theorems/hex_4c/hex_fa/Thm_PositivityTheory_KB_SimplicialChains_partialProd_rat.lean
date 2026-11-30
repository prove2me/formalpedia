-- Prove2me | Theorems.hex_4c.hex_fa.Thm_PositivityTheory_KB_SimplicialChains_partialProd_rat
-- name    : PositivityTheory.KB.SimplicialChains.partialProd_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:36:47.949186+00:00
-- url     : https://prove2.me/theorems/4cfad21c-9436-4936-af39-506615cacd80
-- title:
--   Simplicial Chains: partial Prod rat
-- statement:
--   The Simplicial Chains construction uses the partial Prod rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L201-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L201-L206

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

theorem PositivityTheory.KB.SimplicialChains.partialProd_rat {n : ℕ} (x : Fin (n + 1) → G) :
    Fin.partialProd (rat x) = fun k => (x 0)⁻¹ * x k := by sorry
