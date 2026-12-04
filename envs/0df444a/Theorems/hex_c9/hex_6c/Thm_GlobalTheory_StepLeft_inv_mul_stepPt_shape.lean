-- Prove2me | Theorems.hex_c9.hex_6c.Thm_GlobalTheory_StepLeft_inv_mul_stepPt_shape
-- name    : GlobalTheory.StepLeft.inv_mul_stepPt_shape
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:55:54.210137+00:00
-- url     : https://prove2.me/theorems/c96c8f19-4263-5957-bab9-40ad1b4ba5a6
-- title:
--   Step Left: inv mul step Pt shape
-- statement:
--   The Step Left construction uses the inv mul step Pt shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PeriodStepInvMulPointShape.lean#L79-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PeriodStepInvMulPointShape.lean#L79-L94

import Mathlib
import Definitions.hex_e9.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepLin
import Definitions.hex_2a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodStepInvMulPointShape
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
open GlobalTheory.TopLevelInv GlobalTheory.StepLeft Classical
noncomputable section
open GlobalTheory GlobalTheory.StepLeft

theorem GlobalTheory.StepLeft.inv_mul_stepPt_shape : ∀ {k : Type} [Field k] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ} (v : GL (n ⊕ Fin c) k), v ∈ symN k n c → ∀ (κ : GL n k) (x₀ : Matrix n n' k) (e : StepVar n c n' → k), ((v * embX c κ)⁻¹).val * stepPt x₀ e = stepPt ((κ⁻¹).val * x₀) (fun a => (((v * embX c κ)⁻¹).val * stepPt x₀ e : Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k) a.1.1 a.1.2) := by sorry
