-- Prove2me | Theorems.hex_cb.hex_67.Thm_GlobalTheory_UnfoldSum_free_small
-- name    : GlobalTheory.UnfoldSum.free_small
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:50:16.287538+00:00
-- url     : https://prove2.me/theorems/cb673b63-e5c4-5937-9856-0b2d35698ab8
-- title:
--   Unfold Sum: free small
-- statement:
--   The Unfold Sum construction uses the free small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingIntegralEqFiniteSumOverNumberField.lean#L224-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingIntegralEqFiniteSumOverNumberField.lean#L224-L242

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c : ℕ}

theorem GlobalTheory.UnfoldSum.free_small (ϖ : kˣ) (hv : valuation k (ϖ : k) < 1) {B : ℕ}
    (y : {rs : (U ⊕ Fin c) × (U' ⊕ Fin (c + 1)) // Free 1 rs} → k)
    (hy : ∀ i, valuation k (y i) ≤ valuation k ((ϖ : k) ^ B)) :
    MaxM ((typeFrame ϖ (Equiv.refl (U ⊕ Fin c))).coords (typeFrame ϖ (Equiv.refl (U' ⊕ Fin (c + 1)))) (freeMat y)) := by sorry
