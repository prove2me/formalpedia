-- Prove2me | Theorems.hex_b4.hex_70.Thm_GlobalTheory_MixedTerm_DerLaw_trace_map_mul
-- name    : GlobalTheory.MixedTerm.DerLaw.trace_map_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:09:04.938627+00:00
-- url     : https://prove2.me/theorems/b470b70f-155d-560d-891a-046f6bb9e1ab
-- title:
--   Der Law: trace map mul
-- statement:
--   The Der Law construction uses the trace map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelTermDerivAlongRationalPairing.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelTermDerivAlongRationalPairing.lean#L56-L60

import Mathlib
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_44.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermDerivativeIsotropicDirectionStatement
import Definitions.hex_37.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermLinearThetaFunctionsStatement
import Definitions.hex_36.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DRhoSumAndSobOLe
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_32.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermDerivAlongRationalPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
open GlobalTheory GlobalTheory.MixedTerm GlobalTheory.MixedTerm.DerLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.MixedTerm.DerLaw.trace_map_mul (D : D7) (τ : D.what₂.Tau) {m n : ℕ} (P : Matrix (Fin m) (Fin n) D.host.E)
    (x : Matrix (Fin n) (Fin m) D.host.E) :
    Matrix.trace (P.map (tauE D τ) * x.map (tauE D τ)) = tauE D τ (Matrix.trace (P * x)) := by sorry
