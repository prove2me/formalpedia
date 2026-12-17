-- Prove2me | Theorems.hex_71.hex_c8.Thm_GlobalTheory_SwapTrue_exists_adj
-- name    : GlobalTheory.SwapTrue.exists_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:38:58.654369+00:00
-- url     : https://prove2.me/theorems/71c8a5d0-cb9d-5ec9-9af4-2e9e33cba1c7
-- title:
--   Swap True: exists adj
-- statement:
--   The Swap True construction uses the exists adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousLinPow.lean#L90-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousLinPow.lean#L90-L100

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousLinPow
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

theorem GlobalTheory.SwapTrue.exists_adj (hj : j ≤ N) (τ : ι) (a b : Fin N) (hab : (b : ℕ) = a + 1) (hb : (b : ℕ) ≠ j) :
    ∃ (A : ι × Bool) (i i' : Fin (rkB ι N j A)), (i' : ℕ) = i + 1 ∧
      blockEquiv ι N j hj ⟨A, i⟩ = (τ, a) ∧ blockEquiv ι N j hj ⟨A, i'⟩ = (τ, b) := by sorry
