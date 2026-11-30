-- Prove2me | Theorems.hex_cb.hex_a3.Thm_PositivityTheory_KB_SimplicialChains_conj_bd
-- name    : PositivityTheory.KB.SimplicialChains.conj_bd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:55.622054+00:00
-- url     : https://prove2.me/theorems/cba3cf38-8cc2-4ebc-ab73-01ea9a672538
-- title:
--   Simplicial Chains: conj bd
-- statement:
--   The Simplicial Chains construction uses the conj bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L297-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L297-L302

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

theorem PositivityTheory.KB.SimplicialChains.conj_bd (g : G) (m : ℕ) (z : HC G (m + 1)) (hz : ibd G m z = 0) :
    icmap (MulAut.conj g).toMonoidHom (m + 1) z - z ∈ LinearMap.range (ibd G (m + 1)) := by sorry
