-- Prove2me | Theorems.hex_57.hex_e5.Thm_GlobalTheory_SwapTrue_swapAt_comp_equiv
-- name    : GlobalTheory.SwapTrue.swapAt_comp_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:38:14.03146+00:00
-- url     : https://prove2.me/theorems/57e59b0c-f257-529e-ba46-67fef7276462
-- title:
--   Swap True: swap At comp equiv
-- statement:
--   The Swap True construction uses the swap At comp equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousLinPow.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousLinPow.lean#L104-L108

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousLinPow
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.ArInt GlobalTheory.CovTest
open GlobalTheory GlobalTheory.SwapTrue
variable {ι : Type} {N j : ℕ}
open GlobalTheory.FlagPoly

theorem GlobalTheory.SwapTrue.swapAt_comp_equiv {κ : Type} {inst : DecidableEq κ} [DecidableEq ι] (e : κ ≃ ι × Fin N) (p q : κ) (τ : ι)
    (a b : Fin N) (hp : e p = (τ, a)) (hq : e q = (τ, b)) (z : κ) : swapAt τ a b (e z) = e (Equiv.swap p q z) := by sorry
