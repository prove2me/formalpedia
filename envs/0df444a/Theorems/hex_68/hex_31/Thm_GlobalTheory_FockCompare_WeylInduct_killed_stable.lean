-- Prove2me | Theorems.hex_68.hex_31.Thm_GlobalTheory_FockCompare_WeylInduct_killed_stable
-- name    : GlobalTheory.FockCompare.WeylInduct.killed_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:47:28.007728+00:00
-- url     : https://prove2.me/theorems/683199df-5f00-4b2b-8059-4f0fe987672c
-- title:
--   Weyl Induct: killed stable
-- statement:
--   The Weyl Induct construction uses the killed stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemOfIsKilledByOperatorProductsVacuumCreation.lean#L57-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemOfIsKilledByOperatorProductsVacuumCreation.lean#L57-L69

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

theorem GlobalTheory.FockCompare.WeylInduct.killed_stable (a : I → Module.End ℂ M) (E : Module.End ℂ M) (lam : ℂ)
    (h : ∀ i x, a i (E x) = E (a i x) + lam • a i x) (N : ℕ) :
    ∀ (t : ℂ) (x : M), Killed a N x → Killed a N (E x - t • x) := by sorry
