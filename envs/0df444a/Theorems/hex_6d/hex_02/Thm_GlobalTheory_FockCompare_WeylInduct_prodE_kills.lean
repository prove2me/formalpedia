-- Prove2me | Theorems.hex_6d.hex_02.Thm_GlobalTheory_FockCompare_WeylInduct_prodE_kills
-- name    : GlobalTheory.FockCompare.WeylInduct.prodE_kills
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:23:46.376262+00:00
-- url     : https://prove2.me/theorems/6d0202b0-5afd-5f4a-a511-58d48434892c
-- title:
--   Weyl Induct: prod E kills
-- statement:
--   The Weyl Induct construction uses the prod E kills property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemOfIsKilledByOperatorProductsVacuumCreation.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemOfIsKilledByOperatorProductsVacuumCreation.lean#L71-L82

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_22.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemOfIsKilledByOperatorProductsVacuumCreation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockCompare GlobalTheory.FockCompare.WeylInduct
open GlobalTheory.FockCompare
variable {I M : Type} [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.FockCompare.WeylInduct.prodE_kills (a : I → Module.End ℂ M) (E : Module.End ℂ M) (lam : ℂ)
    (h : ∀ i x, a i (E x) = E (a i x) + lam • a i x) (h0 : ∀ x, (∀ i, a i x = 0) → E x = 0) (N : ℕ) :
    ∀ x : M, Killed a N x → prodE E lam N 0 x = 0 := by sorry
