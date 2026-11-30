-- Prove2me | Theorems.hex_ae.hex_8d.Thm_PositivityTheory_KB_SimplicialChains_icmap_single
-- name    : PositivityTheory.KB.SimplicialChains.icmap_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:41.02762+00:00
-- url     : https://prove2.me/theorems/ae8d2731-35db-4aa6-8dd0-fea0ec34c42e
-- title:
--   Simplicial Chains: icmap single
-- statement:
--   The Simplicial Chains construction uses the icmap single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L188-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L188-L190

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

theorem PositivityTheory.KB.SimplicialChains.icmap_single {H : Type} [Group H] (f : G →* H) (m : ℕ) (x : Fin m → G) (r : ℝ) :
    icmap f m (Finsupp.single x r) = Finsupp.single (fun i => f (x i)) r := by sorry
