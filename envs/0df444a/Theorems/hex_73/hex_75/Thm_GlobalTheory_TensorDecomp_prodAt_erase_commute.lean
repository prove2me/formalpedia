-- Prove2me | Theorems.hex_73.hex_75.Thm_GlobalTheory_TensorDecomp_prodAt_erase_commute
-- name    : GlobalTheory.TensorDecomp.prodAt_erase_commute
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:16:19.203208+00:00
-- url     : https://prove2.me/theorems/7375f301-6c7e-5829-974e-784650e2a165
-- title:
--   Tensor Decomp: prod At erase commute
-- statement:
--   The Tensor Decomp construction uses the prod At erase commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorDecompositionCommutingFamilies.lean#L171-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorDecompositionCommutingFamilies.lean#L171-L176

import Mathlib
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorDecompositionCommutingFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensorDecomp
open GlobalTheory.Chain.IoLift Module
variable {ι : Type} [Fintype ι] {W : Type} [AddCommGroup W] [Module ℂ W] {G : ι → Type}
  {a : ∀ i, G i → Module.End ℂ W} (hc : ∀ i j, i ≠ j → ∀ g h, a i g * a j h = a j h * a i g)
  {w₀ : W} (s : ∀ i, cyc a i w₀ →ₗ[ℂ] alg a i)

theorem GlobalTheory.TensorDecomp.prodAt_erase_commute [DecidableEq ι] (x : ∀ i, cyc a i w₀) (i : ι) {α : Module.End ℂ W}
    (hα : α ∈ alg a i) : Commute α (prodAt hc s x (Finset.univ.erase i)) := by sorry
