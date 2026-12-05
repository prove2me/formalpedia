-- Prove2me | Theorems.hex_54.hex_5b.Thm_GlobalTheory_UnfoldSum_free_bound
-- name    : GlobalTheory.UnfoldSum.free_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:54:52.775874+00:00
-- url     : https://prove2.me/theorems/545bb938-ff3b-5d87-9bf7-f69e8e2e958d
-- title:
--   Unfold Sum: free bound
-- statement:
--   The Unfold Sum construction uses the free bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingIntegralEqFiniteSumOverNumberField.lean#L205-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingIntegralEqFiniteSumOverNumberField.lean#L205-L222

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

theorem GlobalTheory.UnfoldSum.free_bound (ϖ : kˣ) (hv : valuation k (ϖ : k) < 1) {A : ℕ} (hA : c + 1 ≤ A)
    {x : Matrix (U ⊕ Fin c) (U' ⊕ Fin (c + 1)) k}
    (hx : IntM ((typeFrame ϖ (Equiv.refl (U ⊕ Fin c))).coords (typeFrame ϖ (Equiv.refl (U' ⊕ Fin (c + 1)))) x))
    (rs : (U ⊕ Fin c) × (U' ⊕ Fin (c + 1))) (h : Free 1 rs) :
    valuation k (x rs.1 rs.2) ≤ valuation k (((ϖ ^ A)⁻¹ : kˣ) : k) := by sorry
