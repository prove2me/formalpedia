-- Prove2me | Theorems.hex_7d.hex_56.Thm_PositivityTheory_KB_SimplicialChains_ph_rho
-- name    : PositivityTheory.KB.SimplicialChains.ph_rho
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:37:04.827676+00:00
-- url     : https://prove2.me/theorems/7d5611a3-1318-41f6-926c-51e4c5dd287e
-- title:
--   Simplicial Chains: ph rho
-- statement:
--   The Simplicial Chains construction uses the ph rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L220-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L220-L227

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

theorem PositivityTheory.KB.SimplicialChains.ph_rho (a : G) (n : ℕ) (c : HC G (n + 1)) :
    ph n (rho a (n + 1) c) = icmap (MulAut.conj a⁻¹).toMonoidHom n (ph n c) := by sorry
