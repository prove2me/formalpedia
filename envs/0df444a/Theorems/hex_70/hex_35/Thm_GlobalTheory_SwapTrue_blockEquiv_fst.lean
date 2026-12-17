-- Prove2me | Theorems.hex_70.hex_35.Thm_GlobalTheory_SwapTrue_blockEquiv_fst
-- name    : GlobalTheory.SwapTrue.blockEquiv_fst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:06:59.515511+00:00
-- url     : https://prove2.me/theorems/7035e1ab-3f9b-5e6f-b39d-6371099978e9
-- title:
--   Swap True: block Equiv fst
-- statement:
--   The Swap True construction uses the block Equiv fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousLinPow.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousLinPow.lean#L44-L45

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousLinPow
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

theorem GlobalTheory.SwapTrue.blockEquiv_fst (hj : j ≤ N) (z : Σ a : ι × Bool, Fin (rkB ι N j a)) :
    (blockEquiv ι N j hj z).1 = z.1.1 := by sorry

attribute [defeq] GlobalTheory.SwapTrue.blockEquiv_fst
