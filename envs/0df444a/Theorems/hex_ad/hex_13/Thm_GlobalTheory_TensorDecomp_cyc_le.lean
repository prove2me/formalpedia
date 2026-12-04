-- Prove2me | Theorems.hex_ad.hex_13.Thm_GlobalTheory_TensorDecomp_cyc_le
-- name    : GlobalTheory.TensorDecomp.cyc_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:17:01.379382+00:00
-- url     : https://prove2.me/theorems/ad130e6a-c56f-5922-939e-3a0f99bc4e9c
-- title:
--   Tensor Decomp: cyc le
-- statement:
--   The Tensor Decomp construction uses the cyc le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorDecompositionCommutingFamilies.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorDecompositionCommutingFamilies.lean#L63-L67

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

theorem GlobalTheory.TensorDecomp.cyc_le {i : ι} {w : W} (N : Submodule ℂ W) (hN : ∀ g, ∀ x ∈ N, a i g x ∈ N) (hw : w ∈ N) :
    cyc a i w ≤ N := by sorry
