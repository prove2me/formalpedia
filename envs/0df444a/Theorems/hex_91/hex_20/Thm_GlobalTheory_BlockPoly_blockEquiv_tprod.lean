-- Prove2me | Theorems.hex_91.hex_20.Thm_GlobalTheory_BlockPoly_blockEquiv_tprod
-- name    : GlobalTheory.BlockPoly.blockEquiv_tprod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:02:23.974379+00:00
-- url     : https://prove2.me/theorems/9120e125-2b7a-5bd7-9ac4-9ac9992d25c1
-- title:
--   Block Poly: block Equiv tprod
-- statement:
--   The Block Poly construction uses the block Equiv tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPiTensorMvPolynomialEquivBlocks.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPiTensorMvPolynomialEquivBlocks.lean#L53-L55

import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPiTensorMvPolynomialEquivBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.BlockPoly
variable (ι σ : Type) [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.BlockPoly.blockEquiv_tprod (f : ι → MvPolynomial σ ℂ) :
    blockEquiv ι σ (PiTensorProduct.tprod ℂ f) = ∏ τ, rename (Prod.mk τ) (f τ) := by sorry
