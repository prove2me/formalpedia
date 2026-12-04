-- Prove2me | Theorems.hex_5a.hex_92.Thm_GlobalTheory_TensorDecomp_absIrr_of_irr
-- name    : GlobalTheory.TensorDecomp.absIrr_of_irr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:16:17.293962+00:00
-- url     : https://prove2.me/theorems/5a929e4d-b2d4-55ad-bf98-4db465b785f4
-- title:
--   Tensor Decomp: abs Irr of irr
-- statement:
--   The Tensor Decomp construction uses the abs Irr of irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorDecompositionCommutingFamilies.lean#L114-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorDecompositionCommutingFamilies.lean#L114-L144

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
variable {ι : Type} {W : Type} [AddCommGroup W] [Module ℂ W] {G : ι → Type}
  (a : ∀ i, G i → Module.End ℂ W)
variable {a}

theorem GlobalTheory.TensorDecomp.absIrr_of_irr {K : Type} [AddCommGroup K] [Module ℂ K] [FiniteDimensional ℂ K] [Nontrivial K]
    {H : Type} (b : H → Module.End ℂ K)
    (hb : ∀ N : Submodule ℂ K, (∀ g, ∀ x ∈ N, b g x ∈ N) → N = ⊥ ∨ N = ⊤) : AbsIrr b := by sorry
