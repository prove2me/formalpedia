-- Prove2me | Theorems.hex_63.hex_ff.Thm_GlobalTheory_ConstHT_cot_eq_zero_of_equiv
-- name    : GlobalTheory.ConstHT.cot_eq_zero_of_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:42:15.368631+00:00
-- url     : https://prove2.me/theorems/63ffb395-276c-5d45-8586-0a4684ccef1d
-- title:
--   Const HT: cot eq zero of equiv
-- statement:
--   The Const HT construction uses the cot eq zero of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantPDivGroupOmegaTrivialHodgeTateBasis.lean#L43-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantPDivGroupOmegaTrivialHodgeTateBasis.lean#L43-L62

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_a3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantPDivGroupOmegaTrivialHodgeTateBasis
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
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.ConstHT

theorem GlobalTheory.ConstHT.cot_eq_zero_of_equiv {O A : Type} [CommRing O] [IsDomain O] [CommRing A] [Bialgebra O A]
    {N : ℕ} (e : A ≃ₐ[O] (Fin N → O)) (w : Cot O A) : w = 0 := by sorry
