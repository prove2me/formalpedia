-- Prove2me | Theorems.hex_91.hex_26.Thm_GlobalTheory_SphJetCalc_snd_symm
-- name    : GlobalTheory.SphJetCalc.snd_symm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:06:15.511741+00:00
-- url     : https://prove2.me/theorems/912664f2-0b06-5c7c-8015-e49b20aadecf
-- title:
--   Sph Jet Calc: snd symm
-- statement:
--   The Sph Jet Calc construction uses the snd symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HolomorphicLeftInvariantDerivativeCalculusNearOn.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HolomorphicLeftInvariantDerivativeCalculusNearOn.lean#L38-L42

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_ef.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HolomorphicLeftInvariantDerivativeCalculusNearOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJetCalc
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [CompleteSpace B]

theorem GlobalTheory.SphJetCalc.snd_symm {f : A → B} {z : A} (hf : AnalyticAt ℂ f z) (M N : A) :
    fderiv ℂ (fderiv ℂ f) z M N = fderiv ℂ (fderiv ℂ f) z N M := by sorry
