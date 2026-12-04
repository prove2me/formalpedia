-- Prove2me | Theorems.hex_ce.hex_46.Thm_GlobalTheory_ColNorms_Unfold_card_vals_le
-- name    : GlobalTheory.ColNorms.Unfold.card_vals_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:49:20.802216+00:00
-- url     : https://prove2.me/theorems/ce46b20e-8bdd-58d1-b279-d4ca34a7de11
-- title:
--   Unfold: card vals le
-- statement:
--   The Unfold construction uses the card vals le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterSumLocalConstantFifth.lean#L52-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterSumLocalConstantFifth.lean#L52-L75

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_2c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantFourth
import Definitions.hex_f4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSecondStatement
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumModGPeriodValues
import Definitions.hex_b1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantFifth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.Unfold
open GlobalTheory.TopStep GlobalTheory.LastSteps GlobalTheory.PadicUnfold GlobalTheory.PadicUnfold.Period
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
open Classical

theorem GlobalTheory.ColNorms.Unfold.card_vals_le (hq : (Formalism.L2.Col.qOf P).Prime) (A B c : ℕ) :
    ((LocE.valsQ E (Formalism.L2.Col.qOf P) A B).filter fun a => IntAt P ((Formalism.L2.Col.qOf P : E) ^ c * a)).card ≤
      Formalism.L2.Col.qOf P ^ (B + c) := by sorry
