-- Prove2me | Theorems.hex_90.hex_c7.Thm_GlobalTheory_PhaseStep_simple_rel
-- name    : GlobalTheory.PhaseStep.simple_rel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:43:44.978176+00:00
-- url     : https://prove2.me/theorems/90c73d19-cbc3-59e5-abcf-ff5d5621f1b9
-- title:
--   Phase Step: simple rel
-- statement:
--   The Phase Step construction uses the simple rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiPhaseAdjacentStepsInvariantVertex.lean#L176-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiPhaseAdjacentStepsInvariantVertex.lean#L176-L203

import Mathlib
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseUnipotentVolumeConjDiagonalEq
import Definitions.hex_49.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPhaseAdjacentStepsInvariantVertex
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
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

theorem GlobalTheory.PhaseStep.simple_rel (hV : ∀ r s, ordL (c + 1) s ≤ ordL (c + 1) r → V r s = (1 : Matrix _ _ k) r s)
    (hW : ∀ r s, ordL (c + 1) s ≤ ordL (c + 1) r → W r s = (1 : Matrix _ _ k) r s) (hVW : V * W = 1) (l : Fin c) :
    V (.inr l.castSucc) (.inr l.succ) + W (.inr l.castSucc) (.inr l.succ) +
      (if 2 * l.val + 1 = c then ∑ x, V (.inr l.castSucc) (.inl x) * W (.inl x) (.inr l.succ) else 0) = 0 := by sorry
