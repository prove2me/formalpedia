-- Prove2me | Theorems.hex_db.hex_0f.Thm_GlobalTheory_PhaseStep_stepPt_lr_zero
-- name    : GlobalTheory.PhaseStep.stepPt_lr_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:44:50.800521+00:00
-- url     : https://prove2.me/theorems/db0f6190-b51c-5cba-a167-c1b8722e77d9
-- title:
--   Phase Step: step Pt lr zero
-- statement:
--   The Phase Step construction uses the step Pt lr zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiPhaseAdjacentStepsInvariantVertex.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiPhaseAdjacentStepsInvariantVertex.lean#L70-L76

import Mathlib
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseUnipotentVolumeConjDiagonalEq
import Definitions.hex_49.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPhaseAdjacentStepsInvariantVertex
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
noncomputable section
open GlobalTheory GlobalTheory.PhaseStep
open GlobalTheory.DiagVol
variable {k : Type} [Field k] {n n' : Type} {c : ℕ}

theorem GlobalTheory.PhaseStep.stepPt_lr_zero (x₀ : Matrix n n' k) (e : StepVar n c n' → k) (r : n) (i : Fin (c + 1))
    (h : i.val < c / 2 ∨ (i.val = c / 2 ∧ c % 2 = 1)) : stepPt x₀ e (.inl r) (.inr i) = 0 := by sorry
