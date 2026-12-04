-- Prove2me | Theorems.hex_8e.hex_81.Thm_GlobalTheory_Survey_SobolevContinuityLowGeneration_eq_zero_of_lowGenerates
-- name    : GlobalTheory.Survey.SobolevContinuityLowGeneration.eq_zero_of_lowGenerates
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:28:51.123797+00:00
-- url     : https://prove2.me/theorems/8e810f57-80b9-5dbc-95d4-5e9ed36c154e
-- title:
--   Sobolev Continuity Low Generation: eq zero of low Generates
-- statement:
--   The Sobolev Continuity Low Generation construction uses the eq zero of low Generates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SobolevContinuityLowGeneration.lean#L70-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SobolevContinuityLowGeneration.lean#L70-L96

import Mathlib
import Definitions.hex_47.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityAt
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.SobolevContinuityLowGeneration
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}

theorem GlobalTheory.Survey.SobolevContinuityLowGeneration.eq_zero_of_lowGenerates {θ} {M : DSModel V S} (hM : ∀ τ, LowGenerates M τ) {J χ} {U : MMap M}
    (hU : U ∈ Mult θ M J χ) (h0 : ∀ v : ∀ ρ, lowT M ρ, U (fun ρ => (v ρ : M.sm ρ)) = 0) : U = 0 := by sorry
