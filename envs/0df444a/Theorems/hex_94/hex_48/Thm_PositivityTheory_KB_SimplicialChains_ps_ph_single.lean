-- Prove2me | Theorems.hex_94.hex_48.Thm_PositivityTheory_KB_SimplicialChains_ps_ph_single
-- name    : PositivityTheory.KB.SimplicialChains.ps_ph_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:36:36.752839+00:00
-- url     : https://prove2.me/theorems/944889ef-d52b-5210-a95e-a39d2799fbb7
-- title:
--   Simplicial Chains: ps ph single
-- statement:
--   The Simplicial Chains construction uses the ps ph single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L229-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L229-L232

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

theorem PositivityTheory.KB.SimplicialChains.ps_ph_single (n : ℕ) (x : Fin (n + 1) → G) :
    ps n (ph n (Finsupp.single x 1)) = chMap ((x 0)⁻¹ * ·) (n + 1) (Finsupp.single x 1) := by sorry
