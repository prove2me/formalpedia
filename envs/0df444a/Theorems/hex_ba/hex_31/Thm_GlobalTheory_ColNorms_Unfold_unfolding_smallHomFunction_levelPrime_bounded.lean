-- Prove2me | Theorems.hex_ba.hex_31.Thm_GlobalTheory_ColNorms_Unfold_unfolding_smallHomFunction_levelPrime_bounded
-- name    : GlobalTheory.ColNorms.Unfold.unfolding_smallHomFunction_levelPrime_bounded
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:49:10.773058+00:00
-- url     : https://prove2.me/theorems/ba3116e0-4a0e-59ff-8189-7c265b6f606a
-- title:
--   Unfold: unfolding small Hom Function level Prime bounded
-- statement:
--   The Unfold construction uses the unfolding small Hom Function level Prime bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterSumLocalConstantFifth.lean#L90-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterSumLocalConstantFifth.lean#L90-L173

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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.ColNorms.Unfold.unfolding_smallHomFunction_levelPrime_bounded (hq : (Formalism.L2.Col.qOf P).Prime) {n' c' n c : ℕ} (hc : c' = c + 1) (A B : ℕ) (psi : E → K)
    (hpsi : ∀ a, IntAt P ((Formalism.L2.Col.qOf P : E) * a) → psi a ^ Formalism.L2.Col.qOf P = 1)
    (Φ : Loc.SF E K (n' + c') (n + c))
    (hΦ : LocSmall (Formalism.L2.Col.qOf P) (LocE.lamY P (Formalism.L2.Col.qOf P) n' c' fun i => i + 1)
      (LocE.lamY P (Formalism.L2.Col.qOf P) n c fun i => i + 1) Φ 1) :
    LocSmall (Formalism.L2.Col.qOf P) (stdAt E n' P) (stdAt E n P)
      (Loc.E1 psi (LocE.valsQ E (Formalism.L2.Col.qOf P) A B) (((Formalism.L2.Col.qOf P : K) ^ B)⁻¹) Φ)
      ((Formalism.L2.Col.qOf P : ℝ) ^ (c' * ((n + c) * (n' + c')))) := by sorry
