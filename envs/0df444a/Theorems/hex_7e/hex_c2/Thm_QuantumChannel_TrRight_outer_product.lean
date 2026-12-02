-- Prove2me | Theorems.hex_7e.hex_c2.Thm_QuantumChannel_TrRight_outer_product
-- name    : QuantumChannel.TrRight_outer_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:42:31.480417+00:00
-- url     : https://prove2.me/theorems/7ec2d16e-bbf5-589e-a125-680e151fa8b0
-- title:
--   Quantum Channel: Tr Right outer product
-- statement:
--   Source: John Watrous, "The Theory of Quantum Information" (Cambridge University Press, 2018), Eq.
--   (1.121). Partial correspondence to a corollary obtained from the definition of the right partial
--   trace. Expand rank-one operators in a finite orthonormal basis of the factor being traced out.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L443-L459
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L443-L459

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.TrRight_outer_product
    {κ : Type*} [DecidableEq κ] [Fintype κ]
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    (b : OrthonormalBasis κ ℂ F) (u v : E ⊗[ℂ] F) :
    traceOutRight (ℋ₂ := E) (ℋ₃ := F) (outer_product u v) =
      ∑ i : κ,
        outer_product
          (tensorRightSlice (E := E) (F := F) b i u)
          (tensorRightSlice (E := E) (F := F) b i v) := by sorry
