-- Prove2me | Theorems.hex_ae.hex_80.Thm_GlobalTheory_TensorDecomp_prodAt_insert
-- name    : GlobalTheory.TensorDecomp.prodAt_insert
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:17:01.165354+00:00
-- url     : https://prove2.me/theorems/ae80edc0-2dbe-5cfa-bf38-fbe568581f88
-- title:
--   Tensor Decomp: prod At insert
-- statement:
--   The Tensor Decomp construction uses the prod At insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorDecompositionCommutingFamilies.lean#L195-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorDecompositionCommutingFamilies.lean#L195-L198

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
variable (hs : ∀ i y, (s i y : Module.End ℂ W) w₀ = y)
include hs
omit hs

theorem GlobalTheory.TensorDecomp.prodAt_insert [DecidableEq ι] (x : ∀ i, cyc a i w₀) {j : ι} {S : Finset ι} (hj : j ∉ S) :
    prodAt hc s x (insert j S) = (s j (x j) : Module.End ℂ W) * prodAt hc s x S := by sorry
