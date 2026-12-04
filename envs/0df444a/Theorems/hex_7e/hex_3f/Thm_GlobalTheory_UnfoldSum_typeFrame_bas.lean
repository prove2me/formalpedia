-- Prove2me | Theorems.hex_7e.hex_3f.Thm_GlobalTheory_UnfoldSum_typeFrame_bas
-- name    : GlobalTheory.UnfoldSum.typeFrame_bas
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:27:00.669217+00:00
-- url     : https://prove2.me/theorems/7e3f25b5-e21c-5f58-9035-9a6e54b49491
-- title:
--   Unfold Sum: type Frame bas
-- statement:
--   The Unfold Sum construction uses the type Frame bas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingIntegralEqFiniteSumOverNumberField.lean#L133-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingIntegralEqFiniteSumOverNumberField.lean#L133-L136

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSumStatement
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.UnfoldSum
variable {k : Type} [Field k]
variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] {m m' : ℕ}

theorem GlobalTheory.UnfoldSum.typeFrame_bas (ϖ : kˣ) : (typeFrame ϖ (Equiv.refl (V ⊕ Fin m))).bas.val = diagonal (wt ϖ) := by sorry
