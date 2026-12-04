-- Prove2me | Theorems.hex_d1.hex_1b.Thm_GlobalTheory_PhaseStep_pair_left
-- name    : GlobalTheory.PhaseStep.pair_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:43:28.591932+00:00
-- url     : https://prove2.me/theorems/d11b3e4c-4290-5ed5-ac00-0bdd14877c91
-- title:
--   Phase Step: pair left
-- statement:
--   The Phase Step construction uses the pair left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiPhaseAdjacentStepsInvariantVertex.lean#L267-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiPhaseAdjacentStepsInvariantVertex.lean#L267-L283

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
variable {k : Type} [Field k] {n n₀ n₂ : Type} [Fintype n₀] [DecidableEq n₀] [Fintype n] [DecidableEq n]
  [Fintype n₂] [DecidableEq n₂] {c : ℕ} {V W : Matrix (n ⊕ Fin (c + 1)) (n ⊕ Fin (c + 1)) k}

theorem GlobalTheory.PhaseStep.pair_left (hW : ∀ r s, ordL (c + 1) s ≤ ordL (c + 1) r → W r s = (1 : Matrix _ _ k) r s)
    (hc : c % 2 = 1) (x₀ : Matrix n n₀ k) (e₀ : StepVar n (c + 1) n₀ → k) (x : n) :
    (W * stepPt x₀ e₀) (.inl x) (.inr ⟨(c + 1) / 2, by omega⟩) =
      stepPt x₀ e₀ (.inl x) (.inr ⟨(c + 1) / 2, by omega⟩) + W (.inl x) (.inr ⟨(c + 1) / 2, by omega⟩) := by sorry
