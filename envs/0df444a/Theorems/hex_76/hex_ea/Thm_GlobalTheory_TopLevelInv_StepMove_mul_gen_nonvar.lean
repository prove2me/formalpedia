-- Prove2me | Theorems.hex_76.hex_ea.Thm_GlobalTheory_TopLevelInv_StepMove_mul_gen_nonvar
-- name    : GlobalTheory.TopLevelInv.StepMove.mul_gen_nonvar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:42:45.756936+00:00
-- url     : https://prove2.me/theorems/76ea049b-2a24-58e4-859d-ebdefb0992bf
-- title:
--   Step Move: mul gen nonvar
-- statement:
--   The Step Move construction uses the mul gen nonvar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StepPointMulPeriodUnipotentGLMeasurePreserving.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StepPointMulPeriodUnipotentGLMeasurePreserving.lean#L87-L98

import Mathlib
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_3b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SecondCountableLocal
import Definitions.hex_77.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralCompBlocks
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_a5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepPointMulPeriodUnipotentGLMeasurePreserving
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
open GlobalTheory GlobalTheory.TopLevelInv
open GlobalTheory.TopLevelInv.StepMove
variable {k : Type} [Field k] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
omit [Fintype n] [DecidableEq n]

theorem GlobalTheory.TopLevelInv.StepMove.mul_gen_nonvar {q : ℕ} (hq : q = c / 2 + 1 ∨ (c % 2 = 1 ∧ q = c / 2 + 2)) {g : GL (n' ⊕ Fin (c + 1)) k}
    (hg : InN q g) (x₀ : Matrix n n' k) (e : StepVar n c n' → k) (r : n ⊕ Fin c) (s : n' ⊕ Fin (c + 1))
    (hv : ¬ (Free (c / 2 + 1) (r, s) ∨ Kept (r, s))) : (stepPt x₀ e * g.val) r s = basePt c x₀ r s := by sorry
