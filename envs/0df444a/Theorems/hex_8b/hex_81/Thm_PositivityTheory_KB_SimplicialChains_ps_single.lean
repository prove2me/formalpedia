-- Prove2me | Theorems.hex_8b.hex_81.Thm_PositivityTheory_KB_SimplicialChains_ps_single
-- name    : PositivityTheory.KB.SimplicialChains.ps_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:20:25.851088+00:00
-- url     : https://prove2.me/theorems/8b81aa19-613f-4748-867b-1944fa51a9a0
-- title:
--   Simplicial Chains: ps single
-- statement:
--   The Simplicial Chains construction uses the ps single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L184-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L184-L186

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

theorem PositivityTheory.KB.SimplicialChains.ps_single (n : ℕ) (x : Fin n → G) (r : ℝ) :
    ps n (Finsupp.single x r) = Finsupp.single (Fin.partialProd x) r := by sorry
