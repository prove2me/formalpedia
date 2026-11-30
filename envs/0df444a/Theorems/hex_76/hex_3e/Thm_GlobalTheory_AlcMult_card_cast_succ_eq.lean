-- Prove2me | Theorems.hex_76.hex_3e.Thm_GlobalTheory_AlcMult_card_cast_succ_eq
-- name    : GlobalTheory.AlcMult.card_cast_succ_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:13:45.193255+00:00
-- url     : https://prove2.me/theorems/763ed1ce-3741-5db8-8c29-2a15f49c50db
-- title:
--   Alc Mult: card cast succ eq
-- statement:
--   The Alc Mult construction uses the card cast succ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ResidueMultisetEqOfShiftedSeriesEq.lean#L115-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ResidueMultisetEqOfShiftedSeriesEq.lean#L115-L123

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_35.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ResidueMultisetEqOfShiftedSeriesEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
open GlobalTheory GlobalTheory.AlcMult

theorem GlobalTheory.AlcMult.card_cast_succ_eq {p : ℕ} {k : Type} [Field k] [CharP k p] [DecidableEq k] {N : ℕ}
    (l : Fin N → ℕ) (z : ZMod p) :
    (Finset.univ.filter fun i => (l i : k) + 1 = ZMod.castHom (dvd_refl p) k z).card =
      (Finset.univ.filter fun i => (l i : ZMod p) = z - 1).card := by sorry
