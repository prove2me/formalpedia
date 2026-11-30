-- Prove2me | Theorems.hex_d2.hex_de.Thm_GlobalTheory_TwoSidedJac_linearIndependent_skew
-- name    : GlobalTheory.TwoSidedJac.linearIndependent_skew
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:38.891731+00:00
-- url     : https://prove2.me/theorems/d2ded4b6-043c-564d-82c8-a11c2c12bf42
-- title:
--   Two Sided Jac: linear Independent skew
-- statement:
--   The Two Sided Jac construction uses the linear Independent skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LinearIndependentSkew.lean#L42-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LinearIndependentSkew.lean#L42-L76

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentSkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.TwoSidedJac
open Kronecker
variable {a : ℕ} {ι : Type} [Fintype ι]

theorem GlobalTheory.TwoSidedJac.linearIndependent_skew
    (e : Module.Basis ι ℝ (skewAdjoint.submodule ℝ (Matrix (Fin a) (Fin a) ℂ))) :
    LinearIndependent ℂ (fun i => (e i : Matrix (Fin a) (Fin a) ℂ)) := by sorry
